module

public import BLTAudit.TorusBalls

@[expose] public section

/-!
# M4. Ball growth epochs on the flat torus (§4.3; roadmap section M, [HLζ] by duality)

For a finite nonempty set `B` of plaquettes on the flat torus of side `d`, the ball growth of §4.3
starts with balls of radius `10` at the plaquette centres, merges overlapping balls (radius of a
merge = sum of radii, centre `torusMerge`) until the balls are disjoint, lets all balls grow
homothetically (radius `ρ · t`) until the first contact, merges again, and so on, until time
`T = R / (10 #B)`. This file records the outcome as an epoch structure and proves:

* `GrowthEpochs d R T B`: the epoch structure (times `t 0 = 1 ≤ … ≤ t K = T`, partitions `P k` of
  `B`, centres `c k S`, rates `ρ k S`, weak disjointness at the end of each epoch, margins `10` at
  its start, nesting of the balls of consecutive epochs, radii `≤ R`);
* `exists_growthEpochs`: such a structure exists when `B ≠ ∅`, `10 #B ≤ R` and `4 R < d`;
* `GrowthEpochs.annuli_disjoint`: the open annuli swept by different (epoch, ball) pairs are
  disjoint;
* `GrowthEpochs.one_le_t`: the times are at least `1`.

The construction works with families of records `(S, c S, r S)` indexed by a finset of blocks
(`GrowthInv`: partition of `B`, positive radii, margins, radius sum `≤ t · 10 #B`;
`GrowthWeakDisj`; `GrowthContained`), one merge (`growthMergeP`, `growthMergeC`, `growthMergeR`),
merging until weakly disjoint (`growth_mergeAll`, strong induction on the number of blocks), the
first contact time `growthTStar`, and an auxiliary epoch structure `GrowthEpochsFrom` with a
general starting time, built by prepending epochs (`GrowthEpochsFrom.cons`) in a strong induction
on the number of blocks (`growth_epochs_from`).

Not proved here: the test function built from the epochs, its plaquette averages, its pairing with
the charges or its Dirichlet energy (M6, M7), the radial logarithms (M5), the discrete duality
(M8), the bound on `10 #B` (M2) or `ZakLowerBoundHyp`; nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

noncomputable section

namespace BLT

/-! ### The epoch structure -/

/-- An epoch structure of the ball growth (§4.3) for the finite set `B` of bad plaquettes on the flat
torus of side `d`, from time `1` to time `T`, with radii at most `R`. In epoch `k` (times
`t k ≤ t ≤ t (k+1)`) the balls are indexed by the blocks `S ∈ P k` (a partition of `B`); block `S`
has centre `c k S` and radius `ρ k S * t`. -/
structure GrowthEpochs (d R T : ℝ) (B : Finset (ℕ × ℕ)) where
  K : ℕ
  t : ℕ → ℝ
  P : ℕ → Finset (Finset (ℕ × ℕ))
  c : ℕ → Finset (ℕ × ℕ) → ℂ
  ρ : ℕ → Finset (ℕ × ℕ) → ℝ
  t_zero : t 0 = 1
  t_K : t K = T
  t_mono : ∀ k < K, t k ≤ t (k + 1)
  part_nonempty : ∀ k < K, ∀ S ∈ P k, S.Nonempty
  part_disj : ∀ k < K, ∀ S ∈ P k, ∀ S' ∈ P k, S ≠ S' → Disjoint S S'
  part_cover : ∀ k < K, (P k).biUnion id = B
  ρ_pos : ∀ k < K, ∀ S ∈ P k, 0 < ρ k S
  disj : ∀ k < K, ∀ S ∈ P k, ∀ S' ∈ P k, S ≠ S' →
    (ρ k S + ρ k S') * t (k + 1) ≤ torusDist d (c k S) (c k S')
  margin : ∀ k < K, ∀ S ∈ P k, ∀ p ∈ S, torusDist d (plaqCenter p) (c k S) + 10 ≤ ρ k S * t k
  nest : ∀ k, k + 1 < K → ∀ S ∈ P k, ∃ S' ∈ P (k + 1), S ⊆ S' ∧
    torusDist d (c k S) (c (k + 1) S') + ρ k S * t (k + 1) ≤ ρ (k + 1) S' * t (k + 1)
  rad : ∀ k < K, ∀ S ∈ P k, ρ k S * t (k + 1) ≤ R

/-! ### Consequences of the structure fields -/

/-- Times are at least `1` on `[0, K]`. -/
theorem GrowthEpochs.one_le_t {d R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B) {k : ℕ}
    (hk : k ≤ E.K) : 1 ≤ E.t k := by
  induction k with
  | zero => exact le_of_eq E.t_zero.symm
  | succ j ih =>
    have h1 : 1 ≤ E.t j := ih (by omega)
    have h2 : E.t j ≤ E.t (j + 1) := E.t_mono j (by omega)
    linarith

/-- Iterated nesting: the end ball of `(k, S)` lies in the start ball of some block of every later
epoch `m`, in centre-distance form. -/
theorem GrowthEpochs.growth_nest_iter {d R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (hd : 0 < d) {k : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ E.P k) :
    ∀ m : ℕ, k < m → m < E.K → ∃ S'' ∈ E.P m,
      torusDist d (E.c k S) (E.c m S'') + E.ρ k S * E.t (k + 1) ≤ E.ρ m S'' * E.t m := by
  intro m
  induction m with
  | zero =>
    intro h
    exact absurd h (Nat.not_lt_zero k)
  | succ m ih =>
    intro hkm hmK
    rcases lt_or_ge k m with hlt | hge
    · obtain ⟨S'', hS'', hle⟩ := ih hlt (by omega)
      obtain ⟨S''', hS''', -, hle'⟩ := E.nest m hmK S'' hS''
      refine ⟨S''', hS''', ?_⟩
      have htri := torusDist_triangle hd (E.c k S) (E.c m S'') (E.c (m + 1) S''')
      have hρ : 0 < E.ρ m S'' := E.ρ_pos m (by omega) S'' hS''
      have hmono : E.t m ≤ E.t (m + 1) := E.t_mono m (by omega)
      have hmul : E.ρ m S'' * E.t m ≤ E.ρ m S'' * E.t (m + 1) :=
        mul_le_mul_of_nonneg_left hmono hρ.le
      linarith
    · have hkm' : k = m := by omega
      obtain ⟨S''', hS''', -, hle'⟩ := E.nest k (by omega) S hS
      rw [← hkm']
      exact ⟨S''', hS''', hle'⟩

/-- Annuli of epochs `k < k'` are disjoint. -/
theorem GrowthEpochs.growth_annuli_lt {d R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (hd : 0 < d) {k k' : ℕ} (hk' : k' < E.K) (hkk : k < k') {S S' : Finset (ℕ × ℕ)}
    (hS : S ∈ E.P k) (hS' : S' ∈ E.P k') (z : ℂ)
    (h2 : torusDist d z (E.c k S) < E.ρ k S * E.t (k + 1))
    (h1' : E.ρ k' S' * E.t k' < torusDist d z (E.c k' S'))
    (h2' : torusDist d z (E.c k' S') < E.ρ k' S' * E.t (k' + 1)) : False := by
  obtain ⟨S'', hS'', hle⟩ := E.growth_nest_iter hd hS k' hkk hk'
  have htri := torusDist_triangle hd z (E.c k S) (E.c k' S'')
  have hin : torusDist d z (E.c k' S'') < E.ρ k' S'' * E.t k' := by linarith
  by_cases hSS : S'' = S'
  · rw [hSS] at hin
    linarith
  · have hdisj := E.disj k' hk' S'' hS'' S' hS' hSS
    have htri2 := torusDist_triangle hd (E.c k' S'') z (E.c k' S')
    have hcomm := torusDist_comm hd (E.c k' S'') z
    have hρ : 0 < E.ρ k' S'' := E.ρ_pos k' hk' S'' hS''
    have hmono : E.t k' ≤ E.t (k' + 1) := E.t_mono k' hk'
    have hmul : E.ρ k' S'' * E.t k' ≤ E.ρ k' S'' * E.t (k' + 1) :=
      mul_le_mul_of_nonneg_left hmono hρ.le
    rw [add_mul] at hdisj
    linarith

/-- Swept annuli of different (epoch, ball) pairs are disjoint (§4.3, "disjointness of swept
annuli"). -/
theorem GrowthEpochs.annuli_disjoint {d R T : ℝ} {B : Finset (ℕ × ℕ)} (E : GrowthEpochs d R T B)
    (hd : 0 < d) {k k' : ℕ} (hk : k < E.K) (hk' : k' < E.K) {S S' : Finset (ℕ × ℕ)}
    (hS : S ∈ E.P k) (hS' : S' ∈ E.P k') (hne : k ≠ k' ∨ S ≠ S') (z : ℂ)
    (h1 : E.ρ k S * E.t k < torusDist d z (E.c k S)) (h2 : torusDist d z (E.c k S) < E.ρ k S * E.t (k + 1))
    (h1' : E.ρ k' S' * E.t k' < torusDist d z (E.c k' S'))
    (h2' : torusDist d z (E.c k' S') < E.ρ k' S' * E.t (k' + 1)) : False := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact E.growth_annuli_lt hd hk' hlt hS hS' z h2 h1' h2'
  · have hne' : S ≠ S' := hne.resolve_left (fun h => h heq)
    rw [← heq] at hS' h2'
    have hdisj := E.disj k hk S hS S' hS' hne'
    have htri := torusDist_triangle hd (E.c k S) z (E.c k S')
    have hcomm := torusDist_comm hd (E.c k S) z
    rw [add_mul] at hdisj
    linarith
  · exact E.growth_annuli_lt hd hk hgt hS' hS z h2' h1 h2

/-! ### Real-number helpers -/

/-- Growth below the contact time keeps two balls weakly disjoint. -/
theorem growth_scaled_le {a b t₀ ts D : ℝ} (hab : 0 < a + b) (ht₀ : 0 < t₀)
    (h : ts ≤ t₀ * D / (a + b)) : (a / t₀ + b / t₀) * ts ≤ D := by
  rw [le_div_iff₀ hab] at h
  have e : (a / t₀ + b / t₀) * ts = ts * (a + b) / t₀ := by ring
  rw [e, div_le_iff₀ ht₀]
  linarith

/-- At the contact time two balls touch. -/
theorem growth_scaled_eq {a b t₀ ts D : ℝ} (hab : 0 < a + b) (ht₀ : 0 < t₀)
    (h : ts = t₀ * D / (a + b)) : D ≤ a / t₀ * ts + b / t₀ * ts := by
  have h' : ts * (a + b) = t₀ * D := (eq_div_iff hab.ne').mp h
  have e : a / t₀ * ts + b / t₀ * ts = ts * (a + b) / t₀ := by ring
  rw [e, h', le_div_iff₀ ht₀]
  linarith

/-- Margin transfer along a containment of balls. -/
theorem growth_margin_transfer {d : ℝ} (hd : 0 < d) {x a b : ℂ} {ra rb : ℝ}
    (hm : torusDist d x a + 10 ≤ ra) (hc : torusDist d a b + ra ≤ rb) :
    torusDist d x b + 10 ≤ rb := by
  have htri := torusDist_triangle hd x a b
  linarith

/-! ### Families of balls -/

/-- Invariants of a family of balls `(S, c S, r S)`, `S ∈ P`, at time `t` (with `M = 10 #B`): the
blocks partition `B`, the radii are positive, the plaquette centres of a block are at distance
`≥ 10` from the boundary of its ball, and the radii sum to at most `t · M`. -/
structure GrowthInv (d M t : ℝ) (B : Finset (ℕ × ℕ)) (P : Finset (Finset (ℕ × ℕ)))
    (c : Finset (ℕ × ℕ) → ℂ) (r : Finset (ℕ × ℕ) → ℝ) : Prop where
  nonempty : ∀ S ∈ P, S.Nonempty
  disj : ∀ S ∈ P, ∀ S' ∈ P, S ≠ S' → Disjoint S S'
  cover : P.biUnion id = B
  pos : ∀ S ∈ P, 0 < r S
  margin : ∀ S ∈ P, ∀ p ∈ S, torusDist d (plaqCenter p) (c S) + 10 ≤ r S
  sum_le : ∑ S ∈ P, r S ≤ t * M

/-- The balls of a family are weakly disjoint. -/
def GrowthWeakDisj (d : ℝ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ)
    (r : Finset (ℕ × ℕ) → ℝ) : Prop :=
  ∀ S ∈ P, ∀ S' ∈ P, S ≠ S' → r S + r S' ≤ torusDist d (c S) (c S')

/-- Every ball of the first family lies in a ball of the second one with a larger block. -/
def GrowthContained (d : ℝ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ)
    (r : Finset (ℕ × ℕ) → ℝ) (P' : Finset (Finset (ℕ × ℕ))) (c' : Finset (ℕ × ℕ) → ℂ)
    (r' : Finset (ℕ × ℕ) → ℝ) : Prop :=
  ∀ S ∈ P, ∃ S' ∈ P', S ⊆ S' ∧ torusDist d (c S) (c' S') + r S ≤ r' S'

theorem growth_contained_refl {d : ℝ} (hd : 0 < d) (P : Finset (Finset (ℕ × ℕ)))
    (c : Finset (ℕ × ℕ) → ℂ) (r : Finset (ℕ × ℕ) → ℝ) : GrowthContained d P c r P c r := by
  unfold GrowthContained
  intro S hS
  refine ⟨S, hS, Finset.Subset.refl S, ?_⟩
  have h0 : torusDist d (c S) (c S) = 0 := torusDist_self hd (c S)
  linarith

theorem growth_contained_trans {d : ℝ} (hd : 0 < d) {P P' P'' : Finset (Finset (ℕ × ℕ))}
    {c c' c'' : Finset (ℕ × ℕ) → ℂ} {r r' r'' : Finset (ℕ × ℕ) → ℝ}
    (h₁ : GrowthContained d P c r P' c' r') (h₂ : GrowthContained d P' c' r' P'' c'' r'') :
    GrowthContained d P c r P'' c'' r'' := by
  unfold GrowthContained at h₁ h₂ ⊢
  intro S hS
  obtain ⟨S', hS', hsub, hle⟩ := h₁ S hS
  obtain ⟨S'', hS'', hsub', hle'⟩ := h₂ S' hS'
  refine ⟨S'', hS'', Finset.Subset.trans hsub hsub', ?_⟩
  have htri := torusDist_triangle hd (c S) (c' S') (c'' S'')
  linarith

/-! ### One merge -/

/-- Blocks after merging `S₁` and `S₂`. -/
def growthMergeP (P : Finset (Finset (ℕ × ℕ))) (S₁ S₂ : Finset (ℕ × ℕ)) :
    Finset (Finset (ℕ × ℕ)) :=
  insert (S₁ ∪ S₂) ((P.erase S₁).erase S₂)

/-- Centres after merging `S₁` and `S₂`. -/
def growthMergeC (d : ℝ) (c : Finset (ℕ × ℕ) → ℂ) (r : Finset (ℕ × ℕ) → ℝ)
    (S₁ S₂ S : Finset (ℕ × ℕ)) : ℂ :=
  if S = S₁ ∪ S₂ then torusMerge d (c S₁) (c S₂) (r S₁) (r S₂) else c S

/-- Radii after merging `S₁` and `S₂`. -/
def growthMergeR (r : Finset (ℕ × ℕ) → ℝ) (S₁ S₂ S : Finset (ℕ × ℕ)) : ℝ :=
  if S = S₁ ∪ S₂ then r S₁ + r S₂ else r S

theorem growthMergeP_mem_iff {P : Finset (Finset (ℕ × ℕ))} {S₁ S₂ T : Finset (ℕ × ℕ)} :
    T ∈ growthMergeP P S₁ S₂ ↔ T = S₁ ∪ S₂ ∨ T ∈ (P.erase S₁).erase S₂ := by
  unfold growthMergeP
  exact Finset.mem_insert

theorem growthMergeP_union_mem {P : Finset (Finset (ℕ × ℕ))} {S₁ S₂ : Finset (ℕ × ℕ)} :
    S₁ ∪ S₂ ∈ growthMergeP P S₁ S₂ := by
  unfold growthMergeP
  exact Finset.mem_insert_self _ _

theorem growthMergeP_mem_of_mem {P : Finset (Finset (ℕ × ℕ))} {S₁ S₂ T : Finset (ℕ × ℕ)}
    (h : T ∈ (P.erase S₁).erase S₂) : T ∈ growthMergeP P S₁ S₂ := by
  unfold growthMergeP
  exact Finset.mem_insert_of_mem h

theorem growthMergeC_union (d : ℝ) (c : Finset (ℕ × ℕ) → ℂ) (r : Finset (ℕ × ℕ) → ℝ)
    (S₁ S₂ : Finset (ℕ × ℕ)) :
    growthMergeC d c r S₁ S₂ (S₁ ∪ S₂) = torusMerge d (c S₁) (c S₂) (r S₁) (r S₂) := by
  unfold growthMergeC
  exact if_pos rfl

theorem growthMergeC_of_ne (d : ℝ) (c : Finset (ℕ × ℕ) → ℂ) (r : Finset (ℕ × ℕ) → ℝ)
    {S₁ S₂ T : Finset (ℕ × ℕ)} (h : T ≠ S₁ ∪ S₂) : growthMergeC d c r S₁ S₂ T = c T := by
  unfold growthMergeC
  exact if_neg h

theorem growthMergeR_union (r : Finset (ℕ × ℕ) → ℝ) (S₁ S₂ : Finset (ℕ × ℕ)) :
    growthMergeR r S₁ S₂ (S₁ ∪ S₂) = r S₁ + r S₂ := by
  unfold growthMergeR
  exact if_pos rfl

theorem growthMergeR_of_ne (r : Finset (ℕ × ℕ) → ℝ) {S₁ S₂ T : Finset (ℕ × ℕ)}
    (h : T ≠ S₁ ∪ S₂) : growthMergeR r S₁ S₂ T = r T := by
  unfold growthMergeR
  exact if_neg h

theorem growth_mem_erase_erase {P : Finset (Finset (ℕ × ℕ))} {S₁ S₂ T : Finset (ℕ × ℕ)}
    (h : T ∈ (P.erase S₁).erase S₂) : T ∈ P ∧ T ≠ S₁ ∧ T ≠ S₂ := by
  rw [Finset.mem_erase, Finset.mem_erase] at h
  exact ⟨h.2.2, h.2.1, h.1⟩

/-- The untouched blocks differ from the merged block. -/
theorem growthMerge_ne_union {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ T : Finset (ℕ × ℕ)}
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (hT : T ∈ (P.erase S₁).erase S₂) :
    T ≠ S₁ ∪ S₂ := by
  obtain ⟨hTP, hT1, -⟩ := growth_mem_erase_erase hT
  intro hTU
  obtain ⟨x, hx⟩ := hI.nonempty S₁ h₁
  have hxT : x ∈ T := by
    rw [hTU]
    exact Finset.mem_union_left S₂ hx
  exact Finset.disjoint_left.mp (hI.disj T hTP S₁ h₁ hT1) hxT hx

/-- A merge lowers the number of blocks. -/
theorem growthMerge_card_lt {P : Finset (Finset (ℕ × ℕ))} {S₁ S₂ : Finset (ℕ × ℕ)}
    (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P) (hne : S₁ ≠ S₂) : (growthMergeP P S₁ S₂).card < P.card := by
  have h₂' : S₂ ∈ P.erase S₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, h₂⟩
  have e1 : (P.erase S₁).card + 1 = P.card := Finset.card_erase_add_one h₁
  have e2 : ((P.erase S₁).erase S₂).card + 1 = (P.erase S₁).card := Finset.card_erase_add_one h₂'
  have e3 : (growthMergeP P S₁ S₂).card ≤ ((P.erase S₁).erase S₂).card + 1 :=
    Finset.card_insert_le _ _
  omega

theorem growthMerge_nonempty {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) :
    ∀ T ∈ growthMergeP P S₁ S₂, T.Nonempty := by
  intro T hT
  rcases growthMergeP_mem_iff.mp hT with hTU | hTr
  · rw [hTU]
    exact Finset.Nonempty.mono Finset.subset_union_left (hI.nonempty S₁ h₁)
  · exact hI.nonempty T (growth_mem_erase_erase hTr).1

theorem growthMerge_disj {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P) :
    ∀ T ∈ growthMergeP P S₁ S₂, ∀ T' ∈ growthMergeP P S₁ S₂, T ≠ T' → Disjoint T T' := by
  intro T hT T' hT' hne
  rcases growthMergeP_mem_iff.mp hT with hTU | hTr
  · rcases growthMergeP_mem_iff.mp hT' with hT'U | hT'r
    · exact absurd (hTU.trans hT'U.symm) hne
    · obtain ⟨hT'P, hT'1, hT'2⟩ := growth_mem_erase_erase hT'r
      rw [hTU]
      exact Finset.disjoint_union_left.mpr
        ⟨hI.disj S₁ h₁ T' hT'P (Ne.symm hT'1), hI.disj S₂ h₂ T' hT'P (Ne.symm hT'2)⟩
  · obtain ⟨hTP, hT1, hT2⟩ := growth_mem_erase_erase hTr
    rcases growthMergeP_mem_iff.mp hT' with hT'U | hT'r
    · rw [hT'U]
      exact Finset.disjoint_union_right.mpr ⟨hI.disj T hTP S₁ h₁ hT1, hI.disj T hTP S₂ h₂ hT2⟩
    · exact hI.disj T hTP T' (growth_mem_erase_erase hT'r).1 hne

theorem growthMerge_cover {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P) (hne : S₁ ≠ S₂) :
    (growthMergeP P S₁ S₂).biUnion id = B := by
  have h₂' : S₂ ∈ P.erase S₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, h₂⟩
  have hP : insert S₁ (insert S₂ ((P.erase S₁).erase S₂)) = P := by
    rw [Finset.insert_erase h₂', Finset.insert_erase h₁]
  calc (growthMergeP P S₁ S₂).biUnion id
      = S₁ ∪ (S₂ ∪ ((P.erase S₁).erase S₂).biUnion id) := by
        simp only [growthMergeP, Finset.biUnion_insert, id_eq, Finset.union_assoc]
    _ = (insert S₁ (insert S₂ ((P.erase S₁).erase S₂))).biUnion id := by
        simp only [Finset.biUnion_insert, id_eq]
    _ = P.biUnion id := by rw [hP]
    _ = B := hI.cover

theorem growthMerge_pos {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P) :
    ∀ T ∈ growthMergeP P S₁ S₂, 0 < growthMergeR r S₁ S₂ T := by
  intro T hT
  rcases growthMergeP_mem_iff.mp hT with hTU | hTr
  · rw [hTU, growthMergeR_union]
    exact add_pos (hI.pos S₁ h₁) (hI.pos S₂ h₂)
  · rw [growthMergeR_of_ne r (growthMerge_ne_union hI h₁ hTr)]
    exact hI.pos T (growth_mem_erase_erase hTr).1

/-- The first merged ball lies in the merged ball. -/
theorem growthMerge_contain_left {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)} (hd : 0 < d)
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P)
    (hle : torusDist d (c S₁) (c S₂) ≤ r S₁ + r S₂) :
    torusDist d (c S₁) (growthMergeC d c r S₁ S₂ (S₁ ∪ S₂)) + r S₁ ≤
      growthMergeR r S₁ S₂ (S₁ ∪ S₂) := by
  rw [growthMergeC_union, growthMergeR_union]
  have h := torusDist_torusMerge_left hd (hI.pos S₁ h₁) (hI.pos S₂ h₂) hle
  linarith

/-- The second merged ball lies in the merged ball. -/
theorem growthMerge_contain_right {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)} (hd : 0 < d)
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P)
    (hle : torusDist d (c S₁) (c S₂) ≤ r S₁ + r S₂) :
    torusDist d (c S₂) (growthMergeC d c r S₁ S₂ (S₁ ∪ S₂)) + r S₂ ≤
      growthMergeR r S₁ S₂ (S₁ ∪ S₂) := by
  rw [growthMergeC_union, growthMergeR_union]
  have h := torusDist_torusMerge_right hd (hI.pos S₁ h₁) (hI.pos S₂ h₂) hle
  linarith

theorem growthMerge_margin {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)} (hd : 0 < d)
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P)
    (hle : torusDist d (c S₁) (c S₂) ≤ r S₁ + r S₂) :
    ∀ T ∈ growthMergeP P S₁ S₂, ∀ p ∈ T,
      torusDist d (plaqCenter p) (growthMergeC d c r S₁ S₂ T) + 10 ≤ growthMergeR r S₁ S₂ T := by
  intro T hT p hp
  rcases growthMergeP_mem_iff.mp hT with hTU | hTr
  · rw [hTU] at hp ⊢
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact growth_margin_transfer hd (hI.margin S₁ h₁ p hp1)
        (growthMerge_contain_left hd hI h₁ h₂ hle)
    · exact growth_margin_transfer hd (hI.margin S₂ h₂ p hp2)
        (growthMerge_contain_right hd hI h₁ h₂ hle)
  · have hTU := growthMerge_ne_union hI h₁ hTr
    rw [growthMergeC_of_ne d c r hTU, growthMergeR_of_ne r hTU]
    exact hI.margin T (growth_mem_erase_erase hTr).1 p hp

/-- A merge preserves the radius sum. -/
theorem growthMerge_sum {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P) (hne : S₁ ≠ S₂) :
    ∑ T ∈ growthMergeP P S₁ S₂, growthMergeR r S₁ S₂ T = ∑ T ∈ P, r T := by
  have h₂' : S₂ ∈ P.erase S₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, h₂⟩
  have hU : S₁ ∪ S₂ ∉ (P.erase S₁).erase S₂ := fun h => growthMerge_ne_union hI h₁ h rfl
  have hrest : ∑ T ∈ (P.erase S₁).erase S₂, growthMergeR r S₁ S₂ T =
      ∑ T ∈ (P.erase S₁).erase S₂, r T :=
    Finset.sum_congr rfl (fun T hT => growthMergeR_of_ne r (growthMerge_ne_union hI h₁ hT))
  have e1 : ∑ T ∈ growthMergeP P S₁ S₂, growthMergeR r S₁ S₂ T =
      growthMergeR r S₁ S₂ (S₁ ∪ S₂) + ∑ T ∈ (P.erase S₁).erase S₂, growthMergeR r S₁ S₂ T :=
    Finset.sum_insert hU
  have e2 : ∑ T ∈ P, r T = r S₁ + (r S₂ + ∑ T ∈ (P.erase S₁).erase S₂, r T) := by
    rw [Finset.add_sum_erase (P.erase S₁) r h₂', Finset.add_sum_erase P r h₁]
  rw [e1, hrest, growthMergeR_union, e2]
  ring

theorem growthMerge_sum_le {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P) (hne : S₁ ≠ S₂) :
    ∑ T ∈ growthMergeP P S₁ S₂, growthMergeR r S₁ S₂ T ≤ t * M := by
  rw [growthMerge_sum hI h₁ h₂ hne]
  exact hI.sum_le

/-- A merge of two touching balls preserves the invariants. -/
theorem growthMerge_inv {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)} (hd : 0 < d)
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P) (hne : S₁ ≠ S₂)
    (hle : torusDist d (c S₁) (c S₂) ≤ r S₁ + r S₂) :
    GrowthInv d M t B (growthMergeP P S₁ S₂) (growthMergeC d c r S₁ S₂) (growthMergeR r S₁ S₂) :=
  ⟨growthMerge_nonempty hI h₁, growthMerge_disj hI h₁ h₂, growthMerge_cover hI h₁ h₂ hne,
    growthMerge_pos hI h₁ h₂, growthMerge_margin hd hI h₁ h₂ hle, growthMerge_sum_le hI h₁ h₂ hne⟩

/-- Every old ball lies in a ball of the merged family. -/
theorem growthMerge_contained {d M t : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S₁ S₂ : Finset (ℕ × ℕ)} (hd : 0 < d)
    (hI : GrowthInv d M t B P c r) (h₁ : S₁ ∈ P) (h₂ : S₂ ∈ P)
    (hle : torusDist d (c S₁) (c S₂) ≤ r S₁ + r S₂) :
    GrowthContained d P c r (growthMergeP P S₁ S₂) (growthMergeC d c r S₁ S₂)
      (growthMergeR r S₁ S₂) := by
  unfold GrowthContained
  intro T hT
  by_cases hT1 : T = S₁
  · rw [hT1]
    exact ⟨S₁ ∪ S₂, growthMergeP_union_mem, Finset.subset_union_left,
      growthMerge_contain_left hd hI h₁ h₂ hle⟩
  · by_cases hT2 : T = S₂
    · rw [hT2]
      exact ⟨S₁ ∪ S₂, growthMergeP_union_mem, Finset.subset_union_right,
        growthMerge_contain_right hd hI h₁ h₂ hle⟩
    · have hTr : T ∈ (P.erase S₁).erase S₂ :=
        Finset.mem_erase.mpr ⟨hT2, Finset.mem_erase.mpr ⟨hT1, hT⟩⟩
      have hTU := growthMerge_ne_union hI h₁ hTr
      refine ⟨T, growthMergeP_mem_of_mem hTr, Finset.Subset.refl T, ?_⟩
      rw [growthMergeC_of_ne d c r hTU, growthMergeR_of_ne r hTU]
      have h0 : torusDist d (c T) (c T) = 0 := torusDist_self hd (c T)
      linarith

/-! ### Merging until weakly disjoint -/

/-- Merge overlapping balls until the family is weakly disjoint (strong induction on the number of
blocks). -/
theorem growth_mergeAll {d M t : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d) :
    ∀ (n : ℕ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ) (r : Finset (ℕ × ℕ) → ℝ),
      P.card = n → GrowthInv d M t B P c r →
      ∃ (P' : Finset (Finset (ℕ × ℕ))) (c' : Finset (ℕ × ℕ) → ℂ) (r' : Finset (ℕ × ℕ) → ℝ),
        GrowthInv d M t B P' c' r' ∧ GrowthWeakDisj d P' c' r' ∧
          GrowthContained d P c r P' c' r' ∧ P'.card ≤ P.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P c r hn hI
    by_cases hex : ∃ S₁ ∈ P, ∃ S₂ ∈ P, S₁ ≠ S₂ ∧ torusDist d (c S₁) (c S₂) < r S₁ + r S₂
    · obtain ⟨S₁, h₁, S₂, h₂, hne, hlt⟩ := hex
      have hI₁ := growthMerge_inv hd hI h₁ h₂ hne hlt.le
      have hC₁ := growthMerge_contained hd hI h₁ h₂ hlt.le
      have hcard := growthMerge_card_lt h₁ h₂ hne
      obtain ⟨P₂, c₂, r₂, hI₂, hW₂, hC₂, hcard₂⟩ :=
        ih (growthMergeP P S₁ S₂).card (lt_of_lt_of_eq hcard hn) (growthMergeP P S₁ S₂)
          (growthMergeC d c r S₁ S₂) (growthMergeR r S₁ S₂) rfl hI₁
      refine ⟨P₂, c₂, r₂, hI₂, hW₂, growth_contained_trans hd hC₁ hC₂, ?_⟩
      omega
    · refine ⟨P, c, r, hI, ?_, growth_contained_refl hd P c r, le_refl _⟩
      unfold GrowthWeakDisj
      intro S hS S' hS' hne
      exact le_of_not_gt (fun hlt => hex ⟨S, hS, S', hS', hne, hlt⟩)

/-! ### The first contact time -/

/-- Contact time `t₀ · dist / (r + r')` of a pair of balls growing homothetically from time `t₀`. -/
def growthContact (d t₀ : ℝ) (c : Finset (ℕ × ℕ) → ℂ) (r : Finset (ℕ × ℕ) → ℝ)
    (x : Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) : ℝ :=
  t₀ * torusDist d (c x.1) (c x.2) / (r x.1 + r x.2)

/-- The end of the epoch: the minimum of `T` and of the contact times of all pairs. -/
def growthTStar (d T t₀ : ℝ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ)
    (r : Finset (ℕ × ℕ) → ℝ) : ℝ :=
  (insert T (P.offDiag.image (growthContact d t₀ c r))).min' (Finset.insert_nonempty _ _)

theorem growthTStar_mem (d T t₀ : ℝ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ)
    (r : Finset (ℕ × ℕ) → ℝ) :
    growthTStar d T t₀ P c r ∈ insert T (P.offDiag.image (growthContact d t₀ c r)) := by
  unfold growthTStar
  exact Finset.min'_mem _ _

theorem growthTStar_le_T (d T t₀ : ℝ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ)
    (r : Finset (ℕ × ℕ) → ℝ) : growthTStar d T t₀ P c r ≤ T := by
  unfold growthTStar
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem growthTStar_le_contact {d T t₀ : ℝ} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} {S S' : Finset (ℕ × ℕ)} (hS : S ∈ P)
    (hS' : S' ∈ P) (hne : S ≠ S') :
    growthTStar d T t₀ P c r ≤ t₀ * torusDist d (c S) (c S') / (r S + r S') := by
  have hmem : (S, S') ∈ P.offDiag := Finset.mem_offDiag.mpr ⟨hS, hS', hne⟩
  have h2 : growthContact d t₀ c r (S, S') ∈ insert T (P.offDiag.image (growthContact d t₀ c r)) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)
  unfold growthTStar
  exact Finset.min'_le _ _ h2

theorem growthTStar_ge {d T t₀ : ℝ} {P : Finset (Finset (ℕ × ℕ))} {c : Finset (ℕ × ℕ) → ℂ}
    {r : Finset (ℕ × ℕ) → ℝ} (ht₀T : t₀ ≤ T) (ht₀ : 0 < t₀) (hpos : ∀ S ∈ P, 0 < r S)
    (hW : GrowthWeakDisj d P c r) : t₀ ≤ growthTStar d T t₀ P c r := by
  unfold GrowthWeakDisj at hW
  unfold growthTStar
  apply Finset.le_min'
  intro y hy
  rcases Finset.mem_insert.mp hy with hyT | hy'
  · rw [hyT]
    exact ht₀T
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'
    obtain ⟨hx1, hx2, hx12⟩ := Finset.mem_offDiag.mp hx
    have hsum : 0 < r x.1 + r x.2 := add_pos (hpos _ hx1) (hpos _ hx2)
    have hw : r x.1 + r x.2 ≤ torusDist d (c x.1) (c x.2) := hW _ hx1 _ hx2 hx12
    rw [← hxy]
    show t₀ ≤ t₀ * torusDist d (c x.1) (c x.2) / (r x.1 + r x.2)
    rw [le_div_iff₀ hsum]
    exact mul_le_mul_of_nonneg_left hw ht₀.le

theorem growthTStar_cases (d T t₀ : ℝ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ)
    (r : Finset (ℕ × ℕ) → ℝ) :
    growthTStar d T t₀ P c r = T ∨ ∃ S₁ ∈ P, ∃ S₂ ∈ P, S₁ ≠ S₂ ∧
      growthTStar d T t₀ P c r = t₀ * torusDist d (c S₁) (c S₂) / (r S₁ + r S₂) := by
  rcases Finset.mem_insert.mp (growthTStar_mem d T t₀ P c r) with h | h
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp h
    obtain ⟨hx1, hx2, hx12⟩ := Finset.mem_offDiag.mp hx
    exact ⟨x.1, hx1, x.2, hx2, hx12, hxeq.symm⟩

/-- The end time of an epoch starting at `t₀` with a weakly disjoint family. -/
theorem growthTStar_exists {d T t₀ : ℝ} {P : Finset (Finset (ℕ × ℕ))} {c : Finset (ℕ × ℕ) → ℂ}
    {r : Finset (ℕ × ℕ) → ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (hpos : ∀ S ∈ P, 0 < r S)
    (hW : GrowthWeakDisj d P c r) :
    ∃ ts : ℝ, t₀ ≤ ts ∧ ts ≤ T ∧
      (∀ S ∈ P, ∀ S' ∈ P, S ≠ S' → ts ≤ t₀ * torusDist d (c S) (c S') / (r S + r S')) ∧
      (ts = T ∨ ∃ S₁ ∈ P, ∃ S₂ ∈ P, S₁ ≠ S₂ ∧
        ts = t₀ * torusDist d (c S₁) (c S₂) / (r S₁ + r S₂)) :=
  ⟨growthTStar d T t₀ P c r, growthTStar_ge ht₀T ht₀ hpos hW, growthTStar_le_T d T t₀ P c r,
    fun _ hS _ hS' hne => growthTStar_le_contact hS hS' hne, growthTStar_cases d T t₀ P c r⟩

/-! ### Facts about one epoch -/

/-- Radii at time `ts` of a family growing from time `t₀`. -/
def growthScale (r : Finset (ℕ × ℕ) → ℝ) (t₀ ts : ℝ) (S : Finset (ℕ × ℕ)) : ℝ := r S / t₀ * ts

theorem growth_epoch_wdisj {d t₀ ts : ℝ} {P : Finset (Finset (ℕ × ℕ))} {c : Finset (ℕ × ℕ) → ℂ}
    {r : Finset (ℕ × ℕ) → ℝ} (hpos : ∀ S ∈ P, 0 < r S) (ht₀ : 0 < t₀)
    (hcont : ∀ S ∈ P, ∀ S' ∈ P, S ≠ S' → ts ≤ t₀ * torusDist d (c S) (c S') / (r S + r S')) :
    ∀ S ∈ P, ∀ S' ∈ P, S ≠ S' → (r S / t₀ + r S' / t₀) * ts ≤ torusDist d (c S) (c S') :=
  fun S hS S' hS' hne =>
    growth_scaled_le (add_pos (hpos S hS) (hpos S' hS')) ht₀ (hcont S hS S' hS' hne)

theorem growth_epoch_margin {d M t₀ : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} (hI : GrowthInv d M t₀ B P c r)
    (ht₀ : 0 < t₀) :
    ∀ S ∈ P, ∀ p ∈ S, torusDist d (plaqCenter p) (c S) + 10 ≤ r S / t₀ * t₀ := by
  intro S hS p hp
  rw [div_mul_cancel₀ (r S) ht₀.ne']
  exact hI.margin S hS p hp

theorem growth_epoch_rad {d M t₀ ts T R : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} (hI : GrowthInv d M t₀ B P c r)
    (ht₀ : 0 < t₀) (hts : t₀ ≤ ts) (htsT : ts ≤ T) (hM : 0 < M) (hTM : T * M = R) :
    ∀ S ∈ P, r S / t₀ * ts ≤ R := by
  intro S hS
  have h1 : r S ≤ ∑ S' ∈ P, r S' := Finset.single_le_sum (fun S' hS' => (hI.pos S' hS').le) hS
  have h2 : r S ≤ t₀ * M := h1.trans hI.sum_le
  have h3 : r S / t₀ ≤ M := by
    rw [div_le_iff₀ ht₀]
    linarith
  have h4 : r S / t₀ * ts ≤ M * ts := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : M * ts ≤ M * T := mul_le_mul_of_nonneg_left htsT hM.le
  linarith

/-- The grown family at time `ts ≥ t₀` satisfies the invariants at time `ts`. -/
theorem growth_scale_inv {d M t₀ ts : ℝ} {B : Finset (ℕ × ℕ)} {P : Finset (Finset (ℕ × ℕ))}
    {c : Finset (ℕ × ℕ) → ℂ} {r : Finset (ℕ × ℕ) → ℝ} (hI : GrowthInv d M t₀ B P c r)
    (ht₀ : 0 < t₀) (hts : t₀ ≤ ts) : GrowthInv d M ts B P c (growthScale r t₀ ts) := by
  have hts0 : 0 < ts := lt_of_lt_of_le ht₀ hts
  refine ⟨hI.nonempty, hI.disj, hI.cover, ?_, ?_, ?_⟩
  · intro S hS
    show 0 < r S / t₀ * ts
    exact mul_pos (div_pos (hI.pos S hS) ht₀) hts0
  · intro S hS p hp
    show torusDist d (plaqCenter p) (c S) + 10 ≤ r S / t₀ * ts
    have h1 := hI.margin S hS p hp
    have h2 : r S / t₀ * t₀ ≤ r S / t₀ * ts :=
      mul_le_mul_of_nonneg_left hts (div_pos (hI.pos S hS) ht₀).le
    rw [div_mul_cancel₀ (r S) ht₀.ne'] at h2
    linarith
  · show ∑ S ∈ P, r S / t₀ * ts ≤ ts * M
    have e : ∑ S ∈ P, r S / t₀ * ts = (∑ S ∈ P, r S) / t₀ * ts := by
      rw [Finset.sum_div, Finset.sum_mul]
    have h1 : (∑ S ∈ P, r S) / t₀ ≤ M := by
      rw [div_le_iff₀ ht₀]
      linarith [hI.sum_le]
    have h2 : (∑ S ∈ P, r S) / t₀ * ts ≤ M * ts := mul_le_mul_of_nonneg_right h1 hts0.le
    rw [e]
    linarith

/-! ### Epoch structures with a general starting time -/

/-- `GrowthEpochs` with starting time `t₀` in place of `1` (auxiliary). -/
structure GrowthEpochsFrom (d R T t₀ : ℝ) (B : Finset (ℕ × ℕ)) where
  K : ℕ
  t : ℕ → ℝ
  P : ℕ → Finset (Finset (ℕ × ℕ))
  c : ℕ → Finset (ℕ × ℕ) → ℂ
  ρ : ℕ → Finset (ℕ × ℕ) → ℝ
  t_zero : t 0 = t₀
  t_K : t K = T
  t_mono : ∀ k < K, t k ≤ t (k + 1)
  part_nonempty : ∀ k < K, ∀ S ∈ P k, S.Nonempty
  part_disj : ∀ k < K, ∀ S ∈ P k, ∀ S' ∈ P k, S ≠ S' → Disjoint S S'
  part_cover : ∀ k < K, (P k).biUnion id = B
  ρ_pos : ∀ k < K, ∀ S ∈ P k, 0 < ρ k S
  disj : ∀ k < K, ∀ S ∈ P k, ∀ S' ∈ P k, S ≠ S' →
    (ρ k S + ρ k S') * t (k + 1) ≤ torusDist d (c k S) (c k S')
  margin : ∀ k < K, ∀ S ∈ P k, ∀ p ∈ S, torusDist d (plaqCenter p) (c k S) + 10 ≤ ρ k S * t k
  nest : ∀ k, k + 1 < K → ∀ S ∈ P k, ∃ S' ∈ P (k + 1), S ⊆ S' ∧
    torusDist d (c k S) (c (k + 1) S') + ρ k S * t (k + 1) ≤ ρ (k + 1) S' * t (k + 1)
  rad : ∀ k < K, ∀ S ∈ P k, ρ k S * t (k + 1) ≤ R

/-- Prepend a value to a sequence. -/
def growthShift {α : Type*} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | k + 1 => f k

theorem growthShift_zero {α : Type*} (a : α) (f : ℕ → α) : growthShift a f 0 = a := rfl

theorem growthShift_succ {α : Type*} (a : α) (f : ℕ → α) (k : ℕ) :
    growthShift a f (k + 1) = f k := rfl

/-- The empty epoch structure (no epochs), when the start time is already `T`. -/
def GrowthEpochsFrom.nil {d R T t₀ : ℝ} {B : Finset (ℕ × ℕ)} (h : t₀ = T) :
    GrowthEpochsFrom d R T t₀ B where
  K := 0
  t := fun _ => t₀
  P := fun _ => ∅
  c := fun _ _ => 0
  ρ := fun _ _ => 0
  t_zero := rfl
  t_K := h
  t_mono := fun k hk => absurd hk (Nat.not_lt_zero k)
  part_nonempty := fun k hk => absurd hk (Nat.not_lt_zero k)
  part_disj := fun k hk => absurd hk (Nat.not_lt_zero k)
  part_cover := fun k hk => absurd hk (Nat.not_lt_zero k)
  ρ_pos := fun k hk => absurd hk (Nat.not_lt_zero k)
  disj := fun k hk => absurd hk (Nat.not_lt_zero k)
  margin := fun k hk => absurd hk (Nat.not_lt_zero k)
  nest := fun k hk => absurd hk (Nat.not_lt_zero (k + 1))
  rad := fun k hk => absurd hk (Nat.not_lt_zero k)

theorem growth_cons_t_mono {d R T t₀ t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) (h_mono : t₀ ≤ t₁) :
    ∀ k < E.K + 1, growthShift t₀ E.t k ≤ growthShift t₀ E.t (k + 1) := by
  intro k hk
  cases k with
  | zero =>
    show t₀ ≤ E.t 0
    rw [E.t_zero]
    exact h_mono
  | succ j =>
    show E.t j ≤ E.t (j + 1)
    exact E.t_mono j (by omega)

theorem growth_cons_part_nonempty {d R T t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    (h_ne : ∀ S ∈ P₀, S.Nonempty) :
    ∀ k < E.K + 1, ∀ S ∈ growthShift P₀ E.P k, S.Nonempty := by
  intro k hk S hS
  cases k with
  | zero => exact h_ne S hS
  | succ j => exact E.part_nonempty j (by omega) S hS

theorem growth_cons_part_disj {d R T t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    (h_disj : ∀ S ∈ P₀, ∀ S' ∈ P₀, S ≠ S' → Disjoint S S') :
    ∀ k < E.K + 1, ∀ S ∈ growthShift P₀ E.P k, ∀ S' ∈ growthShift P₀ E.P k, S ≠ S' →
      Disjoint S S' := by
  intro k hk S hS S' hS' hne
  cases k with
  | zero => exact h_disj S hS S' hS' hne
  | succ j => exact E.part_disj j (by omega) S hS S' hS' hne

theorem growth_cons_part_cover {d R T t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    (h_cover : P₀.biUnion id = B) :
    ∀ k < E.K + 1, (growthShift P₀ E.P k).biUnion id = B := by
  intro k hk
  cases k with
  | zero => exact h_cover
  | succ j => exact E.part_cover j (by omega)

theorem growth_cons_ρ_pos {d R T t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    {ρ₀ : Finset (ℕ × ℕ) → ℝ} (h_pos : ∀ S ∈ P₀, 0 < ρ₀ S) :
    ∀ k < E.K + 1, ∀ S ∈ growthShift P₀ E.P k, 0 < growthShift ρ₀ E.ρ k S := by
  intro k hk S hS
  cases k with
  | zero => exact h_pos S hS
  | succ j => exact E.ρ_pos j (by omega) S hS

theorem growth_cons_disj {d R T t₀ t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    {c₀ : Finset (ℕ × ℕ) → ℂ} {ρ₀ : Finset (ℕ × ℕ) → ℝ}
    (h_wdisj : ∀ S ∈ P₀, ∀ S' ∈ P₀, S ≠ S' → (ρ₀ S + ρ₀ S') * t₁ ≤ torusDist d (c₀ S) (c₀ S')) :
    ∀ k < E.K + 1, ∀ S ∈ growthShift P₀ E.P k, ∀ S' ∈ growthShift P₀ E.P k, S ≠ S' →
      (growthShift ρ₀ E.ρ k S + growthShift ρ₀ E.ρ k S') * growthShift t₀ E.t (k + 1) ≤
        torusDist d (growthShift c₀ E.c k S) (growthShift c₀ E.c k S') := by
  intro k hk S hS S' hS' hne
  cases k with
  | zero =>
    show (ρ₀ S + ρ₀ S') * E.t 0 ≤ torusDist d (c₀ S) (c₀ S')
    rw [E.t_zero]
    exact h_wdisj S hS S' hS' hne
  | succ j => exact E.disj j (by omega) S hS S' hS' hne

theorem growth_cons_margin {d R T t₀ t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    {c₀ : Finset (ℕ × ℕ) → ℂ} {ρ₀ : Finset (ℕ × ℕ) → ℝ}
    (h_margin : ∀ S ∈ P₀, ∀ p ∈ S, torusDist d (plaqCenter p) (c₀ S) + 10 ≤ ρ₀ S * t₀) :
    ∀ k < E.K + 1, ∀ S ∈ growthShift P₀ E.P k, ∀ p ∈ S,
      torusDist d (plaqCenter p) (growthShift c₀ E.c k S) + 10 ≤
        growthShift ρ₀ E.ρ k S * growthShift t₀ E.t k := by
  intro k hk S hS p hp
  cases k with
  | zero => exact h_margin S hS p hp
  | succ j => exact E.margin j (by omega) S hS p hp

theorem growth_cons_nest {d R T t₀ t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    {c₀ : Finset (ℕ × ℕ) → ℂ} {ρ₀ : Finset (ℕ × ℕ) → ℝ}
    (h_nest : 0 < E.K → ∀ S ∈ P₀, ∃ S' ∈ E.P 0, S ⊆ S' ∧
      torusDist d (c₀ S) (E.c 0 S') + ρ₀ S * t₁ ≤ E.ρ 0 S' * t₁) :
    ∀ k, k + 1 < E.K + 1 → ∀ S ∈ growthShift P₀ E.P k, ∃ S' ∈ growthShift P₀ E.P (k + 1),
      S ⊆ S' ∧ torusDist d (growthShift c₀ E.c k S) (growthShift c₀ E.c (k + 1) S') +
        growthShift ρ₀ E.ρ k S * growthShift t₀ E.t (k + 1) ≤
          growthShift ρ₀ E.ρ (k + 1) S' * growthShift t₀ E.t (k + 1) := by
  intro k hk S hS
  cases k with
  | zero =>
    obtain ⟨S', hS', hsub, hle⟩ := h_nest (by omega) S hS
    refine ⟨S', hS', hsub, ?_⟩
    show torusDist d (c₀ S) (E.c 0 S') + ρ₀ S * E.t 0 ≤ E.ρ 0 S' * E.t 0
    rw [E.t_zero]
    exact hle
  | succ j => exact E.nest j (by omega) S hS

theorem growth_cons_rad {d R T t₀ t₁ : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T t₁ B) {P₀ : Finset (Finset (ℕ × ℕ))}
    {ρ₀ : Finset (ℕ × ℕ) → ℝ} (h_rad : ∀ S ∈ P₀, ρ₀ S * t₁ ≤ R) :
    ∀ k < E.K + 1, ∀ S ∈ growthShift P₀ E.P k,
      growthShift ρ₀ E.ρ k S * growthShift t₀ E.t (k + 1) ≤ R := by
  intro k hk S hS
  cases k with
  | zero =>
    show ρ₀ S * E.t 0 ≤ R
    rw [E.t_zero]
    exact h_rad S hS
  | succ j => exact E.rad j (by omega) S hS

/-- Prepend an epoch `[t₀, t₁]` with blocks `P₀`, centres `c₀` and rates `ρ₀` to an epoch
structure starting at `t₁`. -/
def GrowthEpochsFrom.cons {d R T t₀ t₁ : ℝ} {B : Finset (ℕ × ℕ)} (P₀ : Finset (Finset (ℕ × ℕ)))
    (c₀ : Finset (ℕ × ℕ) → ℂ) (ρ₀ : Finset (ℕ × ℕ) → ℝ) (E : GrowthEpochsFrom d R T t₁ B)
    (h_mono : t₀ ≤ t₁) (h_ne : ∀ S ∈ P₀, S.Nonempty)
    (h_disj : ∀ S ∈ P₀, ∀ S' ∈ P₀, S ≠ S' → Disjoint S S') (h_cover : P₀.biUnion id = B)
    (h_pos : ∀ S ∈ P₀, 0 < ρ₀ S)
    (h_wdisj : ∀ S ∈ P₀, ∀ S' ∈ P₀, S ≠ S' → (ρ₀ S + ρ₀ S') * t₁ ≤ torusDist d (c₀ S) (c₀ S'))
    (h_margin : ∀ S ∈ P₀, ∀ p ∈ S, torusDist d (plaqCenter p) (c₀ S) + 10 ≤ ρ₀ S * t₀)
    (h_nest : 0 < E.K → ∀ S ∈ P₀, ∃ S' ∈ E.P 0, S ⊆ S' ∧
      torusDist d (c₀ S) (E.c 0 S') + ρ₀ S * t₁ ≤ E.ρ 0 S' * t₁)
    (h_rad : ∀ S ∈ P₀, ρ₀ S * t₁ ≤ R) : GrowthEpochsFrom d R T t₀ B where
  K := E.K + 1
  t := growthShift t₀ E.t
  P := growthShift P₀ E.P
  c := growthShift c₀ E.c
  ρ := growthShift ρ₀ E.ρ
  t_zero := rfl
  t_K := E.t_K
  t_mono := growth_cons_t_mono E h_mono
  part_nonempty := growth_cons_part_nonempty E h_ne
  part_disj := growth_cons_part_disj E h_disj
  part_cover := growth_cons_part_cover E h_cover
  ρ_pos := growth_cons_ρ_pos E h_pos
  disj := growth_cons_disj E h_wdisj
  margin := growth_cons_margin E h_margin
  nest := growth_cons_nest E h_nest
  rad := growth_cons_rad E h_rad

/-- An epoch structure starting at time `1` is a `GrowthEpochs`. -/
def GrowthEpochsFrom.toGrowthEpochs {d R T : ℝ} {B : Finset (ℕ × ℕ)}
    (E : GrowthEpochsFrom d R T 1 B) : GrowthEpochs d R T B where
  K := E.K
  t := E.t
  P := E.P
  c := E.c
  ρ := E.ρ
  t_zero := E.t_zero
  t_K := E.t_K
  t_mono := E.t_mono
  part_nonempty := E.part_nonempty
  part_disj := E.part_disj
  part_cover := E.part_cover
  ρ_pos := E.ρ_pos
  disj := E.disj
  margin := E.margin
  nest := E.nest
  rad := E.rad

/-! ### The epochs from a weakly disjoint family -/

/-- From a weakly disjoint family at time `t₀ ≤ T` satisfying the invariants, an epoch structure
starting at `t₀` whose first epoch is the given family (strong induction on the number of blocks:
grow until the first contact, merge, recurse). -/
theorem growth_epochs_from {d R T M : ℝ} {B : Finset (ℕ × ℕ)} (hd : 0 < d) (hM : 0 < M)
    (hTM : T * M = R) :
    ∀ (n : ℕ) (t₀ : ℝ) (P : Finset (Finset (ℕ × ℕ))) (c : Finset (ℕ × ℕ) → ℂ)
      (r : Finset (ℕ × ℕ) → ℝ), P.card = n → 0 < t₀ → t₀ ≤ T → GrowthInv d M t₀ B P c r →
      GrowthWeakDisj d P c r →
      ∃ E : GrowthEpochsFrom d R T t₀ B, 0 < E.K ∧ E.P 0 = P ∧ (∀ S, E.c 0 S = c S) ∧
        (∀ S, E.ρ 0 S = r S / t₀) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t₀ P c r hn ht₀ ht₀T hI hW
    obtain ⟨ts, hts, htsT, hcont, hcases⟩ := growthTStar_exists ht₀ ht₀T hI.pos hW
    have hpos0 : ∀ S ∈ P, 0 < r S / t₀ := fun S hS => div_pos (hI.pos S hS) ht₀
    have hwd0 : ∀ S ∈ P, ∀ S' ∈ P, S ≠ S' → (r S / t₀ + r S' / t₀) * ts ≤
        torusDist d (c S) (c S') := growth_epoch_wdisj hI.pos ht₀ hcont
    have hmar0 : ∀ S ∈ P, ∀ p ∈ S, torusDist d (plaqCenter p) (c S) + 10 ≤ r S / t₀ * t₀ :=
      growth_epoch_margin hI ht₀
    have hrad0 : ∀ S ∈ P, r S / t₀ * ts ≤ R := growth_epoch_rad hI ht₀ hts htsT hM hTM
    rcases hcases with hT | ⟨S₁, h₁, S₂, h₂, hne, heq⟩
    · exact ⟨GrowthEpochsFrom.cons P c (fun S => r S / t₀) (GrowthEpochsFrom.nil hT) hts
        hI.nonempty hI.disj hI.cover hpos0 hwd0 hmar0 (fun hK => absurd hK (Nat.lt_irrefl 0))
        hrad0, Nat.succ_pos _, rfl, fun _ => rfl, fun _ => rfl⟩
    · have hts0 : 0 < ts := lt_of_lt_of_le ht₀ hts
      have hI' : GrowthInv d M ts B P c (growthScale r t₀ ts) := growth_scale_inv hI ht₀ hts
      have hle : torusDist d (c S₁) (c S₂) ≤ growthScale r t₀ ts S₁ + growthScale r t₀ ts S₂ :=
        growth_scaled_eq (add_pos (hI.pos S₁ h₁) (hI.pos S₂ h₂)) ht₀ heq
      have hI₁ := growthMerge_inv hd hI' h₁ h₂ hne hle
      have hC₁ := growthMerge_contained hd hI' h₁ h₂ hle
      have hcard₁ := growthMerge_card_lt h₁ h₂ hne
      obtain ⟨P₂, c₂, r₂, hI₂, hW₂, hC₂, hcard₂⟩ :=
        growth_mergeAll hd (growthMergeP P S₁ S₂).card (growthMergeP P S₁ S₂)
          (growthMergeC d c (growthScale r t₀ ts) S₁ S₂) (growthMergeR (growthScale r t₀ ts) S₁ S₂)
          rfl hI₁
      have hlt : P₂.card < n := by omega
      obtain ⟨E', -, hEP, hEc, hEρ⟩ := ih P₂.card hlt ts P₂ c₂ r₂ rfl hts0 htsT hI₂ hW₂
      have hC := growth_contained_trans hd hC₁ hC₂
      unfold GrowthContained at hC
      refine ⟨GrowthEpochsFrom.cons P c (fun S => r S / t₀) E' hts hI.nonempty hI.disj hI.cover
        hpos0 hwd0 hmar0 ?_ hrad0, Nat.succ_pos _, rfl, fun _ => rfl, fun _ => rfl⟩
      intro _ S hS
      obtain ⟨S', hS', hsub, hle'⟩ := hC S hS
      refine ⟨S', ?_, hsub, ?_⟩
      · rw [hEP]
        exact hS'
      · rw [hEc, hEρ, div_mul_cancel₀ _ hts0.ne']
        exact hle'

/-! ### The initial family and the existence theorem -/

theorem growth_init_cover (B : Finset (ℕ × ℕ)) :
    (B.image fun p => ({p} : Finset (ℕ × ℕ))).biUnion id = B := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, hxS⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
    have hxp : x = p := Finset.mem_singleton.mp hxS
    rw [hxp]
    exact hp
  · intro hx
    exact ⟨{x}, Finset.mem_image_of_mem (fun p => ({p} : Finset (ℕ × ℕ))) hx,
      Finset.mem_singleton_self x⟩

/-- The initial family: balls of radius `10` at the centres of the plaquettes of `B`. -/
theorem growth_init_inv {d : ℝ} (hd : 0 < d) (B : Finset (ℕ × ℕ)) :
    GrowthInv d (10 * (B.card : ℝ)) 1 B (B.image fun p => ({p} : Finset (ℕ × ℕ)))
      (fun S => ∑ p ∈ S, plaqCenter p) (fun _ => (10 : ℝ)) := by
  refine ⟨?_, ?_, growth_init_cover B, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.singleton_nonempty p
  · intro S hS S' hS' hne
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨p', -, rfl⟩ := Finset.mem_image.mp hS'
    exact Finset.disjoint_singleton.mpr (fun hpp => hne (by rw [hpp]))
  · intro S _
    show (0 : ℝ) < 10
    norm_num
  · intro S hS p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hS
    have hpq : p = q := Finset.mem_singleton.mp hp
    rw [hpq]
    show torusDist d (plaqCenter q) (∑ x ∈ ({q} : Finset (ℕ × ℕ)), plaqCenter x) + 10 ≤ 10
    rw [Finset.sum_singleton]
    have h0 : torusDist d (plaqCenter q) (plaqCenter q) = 0 := torusDist_self hd (plaqCenter q)
    linarith
  · show ∑ S ∈ B.image (fun p => ({p} : Finset (ℕ × ℕ))), (10 : ℝ) ≤ 1 * (10 * (B.card : ℝ))
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((B.image fun p => ({p} : Finset (ℕ × ℕ))).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_image_le
    linarith

/-- Existence of the ball growth (§4.3): initial radius-10 balls at the bad centres, merged until disjoint
(radius of a merge = sum of radii, `torusMerge` centre), homothetic growth until the first contact, merge, repeat,
stop at `T = R / (10 #B)`. -/
theorem exists_growthEpochs {d R : ℝ} (B : Finset (ℕ × ℕ)) (hB : B.Nonempty)
    (hR : 10 * (B.card : ℝ) ≤ R) (hd : 4 * R < d) :
    Nonempty (GrowthEpochs d R (R / (10 * B.card)) B) := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have hM : (0 : ℝ) < 10 * (B.card : ℝ) := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le hM hR
  have hd0 : 0 < d := by linarith
  have hTM : R / (10 * (B.card : ℝ)) * (10 * (B.card : ℝ)) = R := div_mul_cancel₀ R hM.ne'
  have hT1 : 1 ≤ R / (10 * (B.card : ℝ)) := by
    rw [le_div_iff₀ hM]
    linarith
  obtain ⟨P₁, c₁, r₁, hI₁, hW₁, -, -⟩ :=
    growth_mergeAll hd0 (B.image fun p => ({p} : Finset (ℕ × ℕ))).card
      (B.image fun p => ({p} : Finset (ℕ × ℕ))) _ _ rfl (growth_init_inv hd0 B)
  obtain ⟨E, -⟩ := growth_epochs_from hd0 hM hTM P₁.card 1 P₁ c₁ r₁ rfl one_pos hT1 hI₁ hW₁
  exact ⟨E.toGrowthEpochs⟩

end BLT

end
