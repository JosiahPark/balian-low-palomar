module

public import BLTAudit.TotalCharge
public import BLTAudit.GoodPlaquette
public import BLTAudit.EdgePeriodicity

@[expose] public section

/-!
# M8. Discrete duality for the vortex lower bound [HLζ]

Two facts about a unit array `ζ : ℤ × ℤ → ℂ` and its covariant edge numbers `aQ d ζ`, `aR ζ`
(`BLTAudit/Basic.lean`), used to bound the Zak energy `zakEnergy d ζ` from below by testing against a
plaquette function (roadmap section M, item M8).

* `sum_edge_mul_dual_eq` (discrete Stokes with (L3)): for a twisted array (`IsTwisted d ζ`, `0 < d`)
  and a `d`-periodic plaquette function `Ψ : ℤ → ℤ → ℝ`, with the edge differences
  `X^q_{q,r} = Ψ_{q,r} − Ψ_{q,r−1}` and `X^r_{q,r} = Ψ_{q−1,r} − Ψ_{q,r}`,
  `∑_{q,r<d} (a^q X^q + a^r X^r) = ∑_{q,r<d} Ψ_{q,r} (2π n_{q,r} − 2π/d²)`, where `n = plaquetteCharge`.
  Proof: by `plaquetteCharge_spec` the right side is `∑ Ψ · curl a`; the difference of the two sides is
  a sum of two telescoping sums over one period (`duality_sum_aR_telescope` in `q`,
  `duality_sum_aQ_telescope` in `r`, both via `sum_range_int_telescope` of `TotalCharge.lean`), whose
  boundary terms cancel by the periodicity of `Ψ` and of the edge numbers (`aR_add_period_q`,
  `aQ_add_period_r` of `EdgePeriodicity.lean`).
* `zakEnergy_ge_dual`: for `0 ≤ η ≤ 1` and dual fields `XQ`, `XR` that vanish on the large edges
  (`η ≤ |a|`), `(1 − η²/12) ∑ (2 (a^q X^q + a^r X^r) − (X^q)² − (X^r)²) ≤ zakEnergy d ζ`.
  Proof: `zakEnergy = ∑ (4 sin²(a^r/2) + 4 sin²(a^q/2))` (`zakEnergy_eq_sum_sin_sq`), and edge by edge
  `(1 − η²/12)(2 a X − X²) ≤ 4 sin²(a/2)` (`duality_edge_le`): on a large edge `X = 0`; otherwise
  `|a| < η ≤ 1` and `4 sin²(a/2) ≥ a² − a⁴/12 ≥ (1 − η²/12) a² ≥ (1 − η²/12)(2 a X − X²)`.
  The quartic bound `a² − a⁴/12 ≤ 4 sin²(a/2)` for `|a| ≤ 1` (`duality_sub_quartic_le_four_sin_sq`)
  comes from `|x − sin x| ≤ |x|³/6` (`Real.abs_sub_sin_le`) at `x = a/2`.

Not proved here: the construction of the test function and the bounds on `∑ Ψ n`, `∑ Ψ` and `∑ X²`
(M6, M7), the assembly of (L17) (M9) and the final arithmetic; nothing toward [HA], [HU], [HL],
Theorem 4.1 or Theorem 1.1.
-/

open Finset

namespace BLT

/-- Telescoping in `q` over one period of the `r`-edge terms against a `q`-periodic `Ψ`:
`∑_{q<d} (a^r_{q+1,r} Ψ_{q,r} − a^r_{q,r} Ψ_{q−1,r}) = 0`. -/
theorem duality_sum_aR_telescope {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (Ψ : ℤ → ℤ → ℝ)
    (hq : ∀ q r, Ψ (q + d) r = Ψ q r) (r : ℤ) :
    ∑ q ∈ range d,
      (aR ζ ((q : ℤ) + 1) r * Ψ (q : ℤ) r - aR ζ (q : ℤ) r * Ψ ((q : ℤ) - 1) r) = 0 := by
  have ht : ∑ q ∈ range d,
      (aR ζ ((q : ℤ) + 1) r * Ψ ((q : ℤ) + 1 - 1) r - aR ζ (q : ℤ) r * Ψ ((q : ℤ) - 1) r) =
      aR ζ (d : ℤ) r * Ψ ((d : ℤ) - 1) r - aR ζ 0 r * Ψ (0 - 1) r :=
    sum_range_int_telescope (fun q : ℤ => aR ζ q r * Ψ (q - 1) r) d
  have hc : ∑ q ∈ range d,
      (aR ζ ((q : ℤ) + 1) r * Ψ (q : ℤ) r - aR ζ (q : ℤ) r * Ψ ((q : ℤ) - 1) r) =
      ∑ q ∈ range d,
      (aR ζ ((q : ℤ) + 1) r * Ψ ((q : ℤ) + 1 - 1) r - aR ζ (q : ℤ) r * Ψ ((q : ℤ) - 1) r) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : (q : ℤ) + 1 - 1 = (q : ℤ) := by ring
    rw [e]
  have e1 : aR ζ (d : ℤ) r = aR ζ 0 r := by
    have hp := aR_add_period_q h 0 r
    rwa [zero_add] at hp
  have e2 : Ψ ((d : ℤ) - 1) r = Ψ (0 - 1) r := by
    have hp := hq (0 - 1) r
    have e : (0 : ℤ) - 1 + (d : ℤ) = (d : ℤ) - 1 := by ring
    rwa [e] at hp
  rw [hc, ht, e1, e2, sub_self]

/-- Telescoping in `r` over one period of the `q`-edge terms against an `r`-periodic `Ψ`:
`∑_{r<d} (a^q_{q,r+1} Ψ_{q,r} − a^q_{q,r} Ψ_{q,r−1}) = 0`. -/
theorem duality_sum_aQ_telescope {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d)
    (Ψ : ℤ → ℤ → ℝ) (hr : ∀ q r, Ψ q (r + d) = Ψ q r) (q : ℤ) :
    ∑ r ∈ range d,
      (aQ d ζ q ((r : ℤ) + 1) * Ψ q (r : ℤ) - aQ d ζ q (r : ℤ) * Ψ q ((r : ℤ) - 1)) = 0 := by
  have ht : ∑ r ∈ range d,
      (aQ d ζ q ((r : ℤ) + 1) * Ψ q ((r : ℤ) + 1 - 1) - aQ d ζ q (r : ℤ) * Ψ q ((r : ℤ) - 1)) =
      aQ d ζ q (d : ℤ) * Ψ q ((d : ℤ) - 1) - aQ d ζ q 0 * Ψ q (0 - 1) :=
    sum_range_int_telescope (fun r : ℤ => aQ d ζ q r * Ψ q (r - 1)) d
  have hc : ∑ r ∈ range d,
      (aQ d ζ q ((r : ℤ) + 1) * Ψ q (r : ℤ) - aQ d ζ q (r : ℤ) * Ψ q ((r : ℤ) - 1)) =
      ∑ r ∈ range d,
      (aQ d ζ q ((r : ℤ) + 1) * Ψ q ((r : ℤ) + 1 - 1) - aQ d ζ q (r : ℤ) * Ψ q ((r : ℤ) - 1)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have e : (r : ℤ) + 1 - 1 = (r : ℤ) := by ring
    rw [e]
  have e1 : aQ d ζ q (d : ℤ) = aQ d ζ q 0 := by
    have hp := aQ_add_period_r h hd q 0
    rwa [zero_add] at hp
  have e2 : Ψ q ((d : ℤ) - 1) = Ψ q (0 - 1) := by
    have hp := hr q (0 - 1)
    have e : (0 : ℤ) - 1 + (d : ℤ) = (d : ℤ) - 1 := by ring
    rwa [e] at hp
  rw [hc, ht, e1, e2, sub_self]

/-- **M8, discrete Stokes with (L3).** For a twisted array and a `d`-periodic plaquette function `Ψ`,
the edge numbers paired with the edge differences of `Ψ` give `Ψ` paired with the plaquette curls
`2π n − 2π/d²`. -/
theorem sum_edge_mul_dual_eq {d : ℕ} {ζ : ℤ × ℤ → ℂ} (h : IsTwisted d ζ) (hd : 0 < d) (Ψ : ℤ → ℤ → ℝ)
    (hq : ∀ q r, Ψ (q + d) r = Ψ q r) (hr : ∀ q r, Ψ q (r + d) = Ψ q r) :
    ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      (aQ d ζ q r * (Ψ q r - Ψ q ((r : ℤ) - 1)) + aR ζ q r * (Ψ ((q : ℤ) - 1) r - Ψ q r)) =
    ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      Ψ q r * (2 * Real.pi * (plaquetteCharge d ζ q r : ℝ) - 2 * Real.pi / (d : ℝ) ^ 2) := by
  -- the right side is `∑ Ψ · curl`
  have hcurl : ∑ q ∈ range d, ∑ r ∈ range d,
      Ψ q r * (2 * Real.pi * (plaquetteCharge d ζ q r : ℝ) - 2 * Real.pi / (d : ℝ) ^ 2) =
      ∑ q ∈ range d, ∑ r ∈ range d,
        Ψ q r * (aQ d ζ q r + aR ζ ((q : ℤ) + 1) r - aQ d ζ q ((r : ℤ) + 1) - aR ζ q r) := by
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    have hs := plaquetteCharge_spec d ζ h.norm_eq_one (q : ℤ) (r : ℤ)
    first
      | (rw [hs]; ring1)
      | linear_combination (-(Ψ (q : ℤ) (r : ℤ))) * hs
  -- the left side is `∑ Ψ · curl` minus two telescoping sums
  have hsplit : ∑ q ∈ range d, ∑ r ∈ range d,
      (aQ d ζ q r * (Ψ q r - Ψ q ((r : ℤ) - 1)) + aR ζ q r * (Ψ ((q : ℤ) - 1) r - Ψ q r)) =
      ∑ q ∈ range d, ∑ r ∈ range d,
        Ψ q r * (aQ d ζ q r + aR ζ ((q : ℤ) + 1) r - aQ d ζ q ((r : ℤ) + 1) - aR ζ q r) -
      ∑ q ∈ range d, ∑ r ∈ range d,
        (aR ζ ((q : ℤ) + 1) r * Ψ q r - aR ζ q r * Ψ ((q : ℤ) - 1) r) +
      ∑ q ∈ range d, ∑ r ∈ range d,
        (aQ d ζ q ((r : ℤ) + 1) * Ψ q r - aQ d ζ q r * Ψ q ((r : ℤ) - 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hA : ∑ q ∈ range d, ∑ r ∈ range d,
      (aR ζ ((q : ℤ) + 1) r * Ψ q r - aR ζ q r * Ψ ((q : ℤ) - 1) r) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ => duality_sum_aR_telescope h Ψ hq (r : ℤ)
  have hB : ∑ q ∈ range d, ∑ r ∈ range d,
      (aQ d ζ q ((r : ℤ) + 1) * Ψ q r - aQ d ζ q r * Ψ q ((r : ℤ) - 1)) = 0 :=
    Finset.sum_eq_zero fun q _ => duality_sum_aQ_telescope h hd Ψ hr (q : ℤ)
  first
    | (rw [hsplit, hA, hB, hcurl, sub_zero, add_zero]; done)
    | linarith [hsplit, hA, hB, hcurl]

/-- The quartic lower bound for the edge weight: `a² − a⁴/12 ≤ 4 sin²(a/2)` for `|a| ≤ 1`
(from `|x − sin x| ≤ |x|³/6` at `x = a/2`). -/
theorem duality_sub_quartic_le_four_sin_sq {a : ℝ} (ha : |a| ≤ 1) :
    a ^ 2 - a ^ 4 / 12 ≤ 4 * Real.sin (a / 2) ^ 2 := by
  have ht0 : 0 ≤ |a / 2| := abs_nonneg (a / 2)
  have ht1 : |a / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    linarith
  have hsq4 : |a / 2| ^ 2 ≤ 1 / 4 := by
    have hm : |a / 2| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
    have he : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    linarith
  have hcube : |a / 2| ^ 3 ≤ |a / 2| * (1 / 4) := by
    have hm : |a / 2| * |a / 2| ^ 2 ≤ |a / 2| * (1 / 4) := mul_le_mul_of_nonneg_left hsq4 ht0
    have he : |a / 2| ^ 3 = |a / 2| * |a / 2| ^ 2 := by ring
    rw [he]
    exact hm
  have hsub : |a / 2 - Real.sin (a / 2)| ≤ |a / 2| ^ 3 / 6 := Real.abs_sub_sin_le (a / 2)
  have htri : |a / 2| - |Real.sin (a / 2)| ≤ |a / 2 - Real.sin (a / 2)| :=
    abs_sub_abs_le_abs_sub (a / 2) (Real.sin (a / 2))
  have hlow : |a / 2| - |a / 2| ^ 3 / 6 ≤ |Real.sin (a / 2)| := by linarith
  have hpos : 0 ≤ |a / 2| - |a / 2| ^ 3 / 6 := by linarith
  have hsq : (|a / 2| - |a / 2| ^ 3 / 6) ^ 2 ≤ Real.sin (a / 2) ^ 2 := by
    have hm := pow_le_pow_left₀ hpos hlow 2
    rw [sq_abs (Real.sin (a / 2))] at hm
    exact hm
  have hexp : (|a / 2| - |a / 2| ^ 3 / 6) ^ 2 =
      |a / 2| ^ 2 - (|a / 2| ^ 2) ^ 2 / 3 + (|a / 2| ^ 3) ^ 2 / 36 := by ring
  have h6 : 0 ≤ (|a / 2| ^ 3) ^ 2 / 36 := by positivity
  have habs2 : |a / 2| ^ 2 = a ^ 2 / 4 := by
    rw [sq_abs]
    ring
  rw [habs2] at hexp
  have hfin : a ^ 2 - a ^ 4 / 12 = 4 * (a ^ 2 / 4 - (a ^ 2 / 4) ^ 2 / 3) := by ring
  rw [hfin]
  first
    | linarith
    | nlinarith [hsq, hexp, h6]

/-- One edge of the duality bound: if `X` vanishes when `η ≤ |a|`, and `0 ≤ η ≤ 1`, then
`(1 − η²/12)(2 a X − X²) ≤ 4 sin²(a/2)`. -/
theorem duality_edge_le {η a X : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hX : η ≤ |a| → X = 0) :
    (1 - η ^ 2 / 12) * (2 * a * X - X ^ 2) ≤ 4 * Real.sin (a / 2) ^ 2 := by
  by_cases hlarge : η ≤ |a|
  · have hX0 : X = 0 := hX hlarge
    have hz : (1 - η ^ 2 / 12) * (2 * a * X - X ^ 2) = 0 := by
      rw [hX0]
      ring
    rw [hz]
    positivity
  · have hlt : |a| < η := lt_of_not_ge hlarge
    have ha1 : |a| ≤ 1 := le_trans hlt.le hη1
    have hsin : a ^ 2 - a ^ 4 / 12 ≤ 4 * Real.sin (a / 2) ^ 2 :=
      duality_sub_quartic_le_four_sin_sq ha1
    have ha2 : a ^ 2 ≤ η ^ 2 := by
      have hm := pow_le_pow_left₀ (abs_nonneg a) hlt.le 2
      rw [sq_abs a] at hm
      exact hm
    have hη2 : η ^ 2 ≤ 1 := by
      have hm := pow_le_pow_left₀ hη0 hη1 2
      rw [one_pow] at hm
      exact hm
    have hc : 0 ≤ 1 - η ^ 2 / 12 := by linarith
    have hq : 2 * a * X - X ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg (a - X)]
    have h1 : (1 - η ^ 2 / 12) * (2 * a * X - X ^ 2) ≤ (1 - η ^ 2 / 12) * a ^ 2 :=
      mul_le_mul_of_nonneg_left hq hc
    have h4 : a ^ 2 * a ^ 2 ≤ η ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
    have h5 : (1 - η ^ 2 / 12) * a ^ 2 ≤ a ^ 2 - a ^ 4 / 12 := by
      first
        | linarith
        | nlinarith [h4]
    linarith

/-- **M8, the energy against a dual field.** For a unit array, `0 ≤ η ≤ 1`, and edge fields
`XQ`, `XR` that vanish on the large edges (`η ≤ |a|`),
`(1 − η²/12) ∑ (2 (a^q X^q + a^r X^r) − (X^q)² − (X^r)²) ≤ zakEnergy d ζ`. -/
theorem zakEnergy_ge_dual {d : ℕ} {ζ : ℤ × ℤ → ℂ} (hζ : ∀ p, ‖ζ p‖ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (XQ XR : ℤ → ℤ → ℝ) (hXQ : ∀ q r, η ≤ |aQ d ζ q r| → XQ q r = 0) (hXR : ∀ q r, η ≤ |aR ζ q r| → XR q r = 0) :
    (1 - η ^ 2 / 12) * ∑ q ∈ Finset.range d, ∑ r ∈ Finset.range d,
      (2 * (aQ d ζ q r * XQ q r + aR ζ q r * XR q r) - XQ q r ^ 2 - XR q r ^ 2) ≤ zakEnergy d ζ := by
  rw [zakEnergy_eq_sum_sin_sq d ζ hζ, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hR := duality_edge_le hη0 hη1 (hXR (q : ℤ) (r : ℤ))
  have hQ := duality_edge_le hη0 hη1 (hXQ (q : ℤ) (r : ℤ))
  have e : (1 - η ^ 2 / 12) *
      (2 * (aQ d ζ q r * XQ q r + aR ζ q r * XR q r) - XQ q r ^ 2 - XR q r ^ 2) =
      (1 - η ^ 2 / 12) * (2 * aR ζ q r * XR q r - XR q r ^ 2) +
        (1 - η ^ 2 / 12) * (2 * aQ d ζ q r * XQ q r - XQ q r ^ 2) := by ring
  first
    | (rw [e]; exact add_le_add hR hQ)
    | linarith [hR, hQ]

end BLT
