module

public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.ZeroSource.Limit

/-!
# The second order in the source on a torus

Paper `paper/phi44eps.tex`, lines 5565–5573 (Step 4 of the proof of Theorem 15.3, e.vol.second). The source is `|h(z)| ≤ a r^{-(3+α)/2} (1 + |z|/r)`.

* `quadratic_le`: a quadratic form in the source with the coefficients `U(y,z,w)` is bounded by `a² r^{-(3+α)}` times the sum of `|U|` with an exponential weight in the diameter.
* `firstTerm_sub_le`: (e.vol.zero4) compares the first term of the expansion on the torus with that of the critical field, in all of the torus at once and for every source. So the second term of `𝓡_h` needs no cutoff.
* `firstTerm_le`: (e.vol.second).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.GoodTori

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r c a : ℝ}

/-- The sites `(0,y,z,w)` of the torus as a family in the cube. -/
private def quad (p : TorusSite N × TorusSite N × TorusSite N) : PinnedFamily Site 4 :=
  GoodBounds.repFamily ⟨![0, p.1, p.2.1, p.2.2], fun i hi => by rw [Fin.ext (b := 0) hi]; rfl⟩

omit [NeZero N] in
private theorem quad_injective : Function.Injective (quad : TorusSite N × TorusSite N × TorusSite N → PinnedFamily Site 4) := fun p q h => by
  have h1 := congrArg Subtype.val (GoodBounds.repFamily_injective h)
  exact Prod.ext (congrFun h1 1) (Prod.ext (congrFun h1 2) (congrFun h1 3))

omit [NeZero N] in
private theorem quad_val (p : TorusSite N × TorusSite N × TorusSite N) : (quad p).1 = ![0, torusRep p.1, torusRep p.2.1, torusRep p.2.2] := by
  funext i
  fin_cases i
  · exact GoodBounds.rep_zero
  · rfl
  · rfl
  · rfl

omit [NeZero N] in
private theorem norm_le_diam (p : TorusSite N × TorusSite N × TorusSite N) :
    torusNorm p.1 ≤ siteDiam (quad p).1 ∧ torusNorm p.2.1 ≤ siteDiam (quad p).1 ∧ torusNorm p.2.2 ≤ siteDiam (quad p).1 := by
  have h (i : Fin 4) : siteNorm ((quad p).1 i) ≤ siteDiam (quad p).1 := by
    have h0 : (quad p).1 0 = 0 := (quad p).2 0 rfl
    have h1 : siteNorm ((quad p).1 i) = dist (siteToSpace ((quad p).1 i)) (siteToSpace ((quad p).1 0)) := by rw [dist_eq_norm, ← siteNorm_sub, h0, sub_zero]
    rw [h1]
    exact Metric.dist_le_diam_of_mem (Set.finite_range fun i => siteToSpace ((quad p).1 i)).isBounded ⟨i, rfl⟩ ⟨0, rfl⟩
  exact ⟨h 1, h 2, h 3⟩

theorem one_add_le_exp (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) : 1 + s ≤ (1 + c⁻¹) * Real.exp (c * s) := by
  have h1 := Real.add_one_le_exp (c * s)
  have h2 : s ≤ c⁻¹ * Real.exp (c * s) := by
    rw [le_inv_mul_iff₀ hc]
    linarith
  have h3 : 1 ≤ Real.exp (c * s) := Real.one_le_exp (by positivity)
  linarith

/-- A quadratic form in the source, summed over `y` with an exponential weight. -/
private theorem quadratic_le (hr : 0 < r) (hc : 0 < c) (ha : 0 ≤ a) {P B : ℝ} (hP : 0 ≤ P) {h : TorusField N} (hh : ∀ z, |h z| ≤ a * P * (1 + torusNorm z / r))
    {U : TorusSite N → TorusSite N → TorusSite N → ℝ} {f : PinnedFamily Site 4 → ℝ} (hf : ∀ x, 0 ≤ f x) (hU : ∀ y z w, |U y z w| ≤ f (quad (y, z, w)))
    (hs : Summable fun x : PinnedFamily Site 4 => Real.exp (3 * c * siteDiam x.1 / r) * f x) (hB : ∑' x : PinnedFamily Site 4, Real.exp (3 * c * siteDiam x.1 / r) * f x ≤ B) :
    ∑ y, Real.exp (c * torusNorm y / r) * |1 / 2 * ∑ z, ∑ w, U y z w * h z * h w| ≤ (1 + c⁻¹) ^ 2 * a ^ 2 * P ^ 2 * B := by
  have hterm (y z w : TorusSite N) : Real.exp (c * torusNorm y / r) * |U y z w * h z * h w| ≤
      (1 + c⁻¹) ^ 2 * a ^ 2 * P ^ 2 * (Real.exp (3 * c * siteDiam (quad (y, z, w)).1 / r) * f (quad (y, z, w))) := by
    obtain ⟨d1, d2, d3⟩ := norm_le_diam (y, z, w)
    simp only at d1 d2 d3
    have hz := (hh z).trans (mul_le_mul_of_nonneg_left (one_add_le_exp hc (div_nonneg (FiniteSet.torusNorm_nonneg z) hr.le)) (mul_nonneg ha hP))
    have hw := (hh w).trans (mul_le_mul_of_nonneg_left (one_add_le_exp hc (div_nonneg (FiniteSet.torusNorm_nonneg w) hr.le)) (mul_nonneg ha hP))
    have he : Real.exp (c * torusNorm y / r) * (Real.exp (c * (torusNorm z / r)) * Real.exp (c * (torusNorm w / r))) ≤ Real.exp (3 * c * siteDiam (quad (y, z, w)).1 / r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e1 : c * torusNorm y / r + (c * (torusNorm z / r) + c * (torusNorm w / r)) = c * (torusNorm y + torusNorm z + torusNorm w) / r := by ring
      have e2 : 3 * c * siteDiam (quad (y, z, w)).1 / r = c * (3 * siteDiam (quad (y, z, w)).1) / r := by ring
      rw [e1, e2]
      gcongr
      linarith
    have hci : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
    calc Real.exp (c * torusNorm y / r) * |U y z w * h z * h w| = Real.exp (c * torusNorm y / r) * (|U y z w| * |h z| * |h w|) := by rw [abs_mul, abs_mul]
      _ ≤ Real.exp (c * torusNorm y / r) * (f (quad (y, z, w)) * (a * P * ((1 + c⁻¹) * Real.exp (c * (torusNorm z / r)))) * (a * P * ((1 + c⁻¹) * Real.exp (c * (torusNorm w / r))))) := by
          have := hf (quad (y, z, w))
          have := hU y z w
          gcongr
      _ = (1 + c⁻¹) ^ 2 * a ^ 2 * P ^ 2 * ((Real.exp (c * torusNorm y / r) * (Real.exp (c * (torusNorm z / r)) * Real.exp (c * (torusNorm w / r)))) * f (quad (y, z, w))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (hf _)) (by positivity)
  calc ∑ y, Real.exp (c * torusNorm y / r) * |1 / 2 * ∑ z, ∑ w, U y z w * h z * h w|
      ≤ ∑ y, ∑ z, ∑ w, Real.exp (c * torusNorm y / r) * |U y z w * h z * h w| := by
        refine sum_le_sum fun y _ => ?_
        simp only [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h1 : |∑ z, ∑ w, U y z w * h z * h w| ≤ ∑ z, ∑ w, |U y z w * h z * h w| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [abs_nonneg (∑ z, ∑ w, U y z w * h z * h w)]
    _ ≤ ∑ y, ∑ z, ∑ w, (1 + c⁻¹) ^ 2 * a ^ 2 * P ^ 2 * (Real.exp (3 * c * siteDiam (quad (y, z, w)).1 / r) * f (quad (y, z, w))) :=
        sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ => hterm y z w
    _ = (1 + c⁻¹) ^ 2 * a ^ 2 * P ^ 2 * ∑ p : TorusSite N × TorusSite N × TorusSite N, Real.exp (3 * c * siteDiam (quad p).1 / r) * f (quad p) := by
        simp only [← mul_sum, Fintype.sum_prod_type]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hB) (by positivity)
        rw [← tsum_fintype (L := .unconditional _)]
        exact tsum_comp_le_tsum_of_inj hs (fun x => mul_nonneg (Real.exp_nonneg _) (hf x)) quad_injective

private theorem signed_quad (hr : 0 < r) (y z w : TorusSite N) :
    signedCumulant (torusCutLaw N ε g lam r 0) ![0, y, z, w] = signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) (quad (y, z, w)).1 := by
  rw [quad, GoodBounds.signedCumulant_rep]
  simp [torusCutLawTop, torusCutKernelTop, ENNReal.toReal_ofReal hr.le]

/-- The first term of the expansion for the critical field, for a source in the cube. -/
private theorem firstTerm_eq (h : TorusField N) (y : TorusSite N) : covarianceFirstTerm ε g (criticalMass ε g) r (torusToField N h) 0 (torusRep y) =
    1 / 2 * ∑ z, ∑ w, signedCumulant (criticalCutLaw ε g r 0) (quad (y, z, w)).1 * h z * h w := by
  have hinj : Function.Injective fun p : TorusSite N × TorusSite N => (torusRep p.1, torusRep p.2) := fun p q hpq =>
    Prod.ext (FiniteSet.torusRep_injective (congrArg Prod.fst hpq)) (FiniteSet.torusRep_injective (congrArg Prod.snd hpq))
  have h0 {x : Site} (hx : x ∉ Set.range (torusRep : TorusSite N → Site)) : torusToField N h x = 0 := by
    have h1 : ¬InTorusCube N x := fun h => hx ⟨torusProj N x, h⟩
    simp [torusToField, h1]
  rw [covarianceFirstTerm, ← hinj.tsum_eq, tsum_fintype, Fintype.sum_prod_type, div_eq_inv_mul, one_div]
  · simp only [torusToField_torusRep, quad_val]
  · rintro ⟨u, v⟩ hp
    by_contra hn
    refine hp ?_
    by_cases hu : u ∈ Set.range (torusRep : TorusSite N → Site)
    · have hv : v ∉ Set.range (torusRep : TorusSite N → Site) := by
        rintro ⟨w, rfl⟩
        obtain ⟨z, rfl⟩ := hu
        exact hn ⟨(z, w), rfl⟩
      simp only [h0 hv, mul_zero]
    · simp only [h0 hu, mul_zero, zero_mul]

private theorem size_eq (hr : 0 < r) : (r ^ (-((3 + alphaExp ε) / 2))) ^ 2 * r ^ (3 + 2 * alphaExp ε) = r ^ alphaExp ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- **The first terms on the torus and for the critical field**, summed over the torus. -/
theorem firstTerm_sub_le (hr : 0 < r) (hc : 0 < c) (ha : 0 ≤ a) {h : TorusField N} (hh : ∀ z, |h z| ≤ a * r ^ (-((3 + alphaExp ε) / 2)) * (1 + torusNorm z / r)) {A : ℝ}
    (hs : Summable fun x : PinnedFamily Site 4 => Real.exp (3 * c * siteDiam x.1 / r) *
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1|)
    (hA : ∑' x : PinnedFamily Site 4, Real.exp (3 * c * siteDiam x.1 / r) *
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1| ≤ A * r ^ (3 + 2 * alphaExp ε)) :
    ∑ y, Real.exp (c * torusNorm y / r) * |1 / 2 * ∑ z, ∑ w, signedCumulant (torusCutLaw N ε g lam r 0) ![0, y, z, w] * h z * h w -
      covarianceFirstTerm ε g (criticalMass ε g) r (torusToField N h) 0 (torusRep y)| ≤ (1 + c⁻¹) ^ 2 * a ^ 2 * A * r ^ alphaExp ε := by
  have key := quadratic_le hr hc ha (Real.rpow_nonneg hr.le _) hh
    (U := fun y z w => signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) (quad (y, z, w)).1 - signedCumulant (criticalCutLaw ε g r 0) (quad (y, z, w)).1)
    (f := fun x => |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1|) (fun _ => abs_nonneg _) (fun _ _ _ => le_rfl) hs hA
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (key.trans_eq ?_)
  · simp only [signed_quad hr, firstTerm_eq, ← mul_sub, ← sum_sub_distrib, sub_mul]
  · rw [← size_eq (ε := ε) hr]
    ring

/-- **(e.vol.second)** -/
theorem firstTerm_le (hr : 0 < r) (hc : 0 < c) (ha : 0 ≤ a) {h : TorusField N} (hh : ∀ z, |h z| ≤ a * r ^ (-((3 + alphaExp ε) / 2)) * (1 + torusNorm z / r)) {A A' : ℝ}
    (h0 : ∀ x : PinnedFamily Site 4, 0 ≤ signedCumulant (criticalCutLaw ε g r 0) x.1)
    (hs : Summable fun x : PinnedFamily Site 4 => Real.exp (3 * c * siteDiam x.1 / r) *
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1|)
    (hA : ∑' x : PinnedFamily Site 4, Real.exp (3 * c * siteDiam x.1 / r) *
      |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1| ≤ A * r ^ (3 + 2 * alphaExp ε))
    (hs' : Summable fun x : PinnedFamily Site 4 => Real.exp (3 * c * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1)
    (hA' : ∑' x : PinnedFamily Site 4, Real.exp (3 * c * siteDiam x.1 / r) * signedCumulant (criticalCutLaw ε g r 0) x.1 ≤ A' * r ^ (3 + 2 * alphaExp ε)) :
    ∑ y, Real.exp (c * torusNorm y / r) * |1 / 2 * ∑ z, ∑ w, signedCumulant (torusCutLaw N ε g lam r 0) ![0, y, z, w] * h z * h w| ≤
      (1 + c⁻¹) ^ 2 * a ^ 2 * (A + A') * r ^ alphaExp ε := by
  have hsum := hs.add hs'
  have key := quadratic_le hr hc ha (Real.rpow_nonneg hr.le _) hh
    (U := fun y z w => signedCumulant (torusCutLaw N ε g lam r 0) ![0, y, z, w])
    (f := fun x => |signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 - signedCumulant (criticalCutLaw ε g r 0) x.1| + signedCumulant (criticalCutLaw ε g r 0) x.1)
    (B := (A + A') * r ^ (3 + 2 * alphaExp ε))
    (fun x => add_nonneg (abs_nonneg _) (h0 x)) (fun y z w => by
      rw [signed_quad hr]
      have h1 := abs_add_le (signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) (quad (y, z, w)).1 - signedCumulant (criticalCutLaw ε g r 0) (quad (y, z, w)).1)
        (signedCumulant (criticalCutLaw ε g r 0) (quad (y, z, w)).1)
      rwa [sub_add_cancel, abs_of_nonneg (h0 _)] at h1)
    (by simpa only [mul_add] using hsum) (by
      simp only [mul_add]
      rw [hs.tsum_add hs', add_mul]
      exact add_le_add hA hA')
  refine key.trans_eq ?_
  rw [← size_eq (ε := ε) hr]
  ring

end Phi44Eps.Proofs.GoodTori
