module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry
public import SigmaModel.Proofs.Cal.ScalarLong.Test
public import SigmaModel.Proofs.Cal.ScalarLong.Tools

/-!
# Strengths, separation and integrability, for `TiltSeparatedTrace` (P2:L5398–5416)

The strength at depth `l` is comparable with `H + l`, so a separation `(H+l)^A₀` of the offsets
dominates any fixed power of the strength. Translates of one block corner by the offsets keep the
distances of the offsets on large periods.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltSeparatedTrace

open Cal

/-- Distances between translates of one block corner are the distances of the offsets, as long
as the period is more than twice as large. -/
theorem siteDist_placed {R R' : ℕ} [NeZero R'] (L j : ℕ) (x : Site R R) (a b : Site 0 0)
    (h : 2 * siteDist a b < R') :
    siteDist (placed L j x a : Site R' R') (placed L j x b) = siteDist a b := by
  have key : ∀ (c : ℕ) (u v : ZMod 0), 2 * (u - v).valMinAbs.natAbs < R' →
      (((c : ZMod R') + (u.valMinAbs : ZMod R')) -
        ((c : ZMod R') + (v.valMinAbs : ZMod R'))).valMinAbs.natAbs =
        (u - v).valMinAbs.natAbs := by
    intro c u v huv
    simp only [ZMod.valMinAbs_def_zero] at huv ⊢
    let u' : ℤ := u
    let v' : ℤ := v
    change 2 * (u' - v').natAbs < R' at huv
    change (((c : ZMod R') + (u' : ZMod R')) -
      ((c : ZMod R') + (v' : ZMod R'))).valMinAbs.natAbs = (u' - v').natAbs
    have he : ((c : ZMod R') + (u' : ZMod R')) - ((c : ZMod R') + (v' : ZMod R')) =
        ((u' - v' : ℤ) : ZMod R') := by
      push_cast
      ring
    have hv : (((u' - v' : ℤ) : ZMod R')).valMinAbs = u' - v' :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, Set.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    rw [he, hv]
  unfold siteDist at h ⊢
  unfold placed
  dsimp only
  rw [key _ a.1 b.1 (by omega), key _ a.2 b.2 (by omega)]

/-- On a square of side `h` above the diameter of the offsets, with `2h` at most the terminal
period, the sites of one anchor have the distances of the offsets at every level. -/
theorem siteDist_anchor {s : Schedule} (hs : s.Valid) (i : Fin (s.J+1)) (l : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) (A : Finset (Site 0 0)) {h : ℕ}
    (hh : (A ×ˢ A).sup (fun p => siteDist p.1 p.2) + 1 ≤ h) (hside : 2*h ≤ s.sideAt true s.J)
    (a c : A) :
    siteDist (placed s.L l x a.1 : s.LevelSite true i) (placed s.L l x c.1) =
      siteDist a.1 c.1 := by
  have : NeZero (s.sideAt true i) := s.levelNeZero hs true i
  have hRle : s.sideAt true s.J ≤ s.sideAt true i := by
    have h := CalEntropyJoint.sideAt_reference (Fin.le_last i)
    rw [Fin.val_last] at h
    rw [h]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.2.1; omega) _)
  have hle : siteDist a.1 c.1 ≤ (A ×ˢ A).sup (fun p => siteDist p.1 p.2) :=
    Finset.le_sup (f := fun p : Site 0 0 × Site 0 0 => siteDist p.1 p.2)
      (b := (a.1, c.1)) (Finset.mem_product.mpr ⟨a.2, c.2⟩)
  exact siteDist_placed _ _ _ _ _ (by omega)

/-- The strength at depth `l` is comparable with `H + l`. -/
theorem strength_bounds {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
    {E : Reference D true} (hE : E.Valid r) (hCL : 0 < r.CL) (i : Fin (s.J+1)) {l : ℕ}
    (hl : depth i = l) {H : ℝ} (hH : s.H = H) (hH0 : 0 ≤ H) :
    D.b i.val ≤ max r.CL 1 * (H + l) ∧ H + l ≤ max r.CL 1 * D.b i.val := by
  have hclock := CalScalarLong.clock_bounds hE i
  have hb0 : 0 ≤ D.b i.val := zero_le_one.trans (CalScalarLong.one_le_strength hE i)
  have hdl : s.J - i.val = l := hl
  rw [hdl, hH] at hclock
  refine ⟨hclock.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg hH0 (Nat.cast_nonneg _))), ?_⟩
  refine ((div_le_iff₀ hCL).mp hclock.2.1).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hb0

/-- The powers of the strength which appear after restoring the scale. -/
theorem strength_powers {b CL X ν M : ℝ} {m : ℕ} (hb : 0 < b) (hX : 0 < X) (hup : b ≤ CL * X)
    (hlow : X ≤ CL * b) (hν : 0 ≤ ν) (hM : M = ν * m + 2) :
    (b ^ ν) ^ m * b^(-M) ≤ CL^2 * X^(-2 : ℝ) ∧ (b ^ ν) ^ m ≤ (CL * X) ^ (ν * m) := by
  constructor
  · have h1 : (b ^ ν) ^ m * b^(-M) = (b^2)⁻¹ := by
      rw [← Real.rpow_natCast (b ^ ν) m, ← Real.rpow_mul hb.le, ← Real.rpow_add hb,
        show ν * m + -M = -(2:ℕ) by rw [hM]; push_cast; ring, Real.rpow_neg hb.le,
        Real.rpow_natCast]
    have h2 : X^(-2 : ℝ) = (X^2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2:ℕ) by norm_num, Real.rpow_neg hX.le, Real.rpow_natCast]
    rw [h1, h2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
      (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hX.le hlow 2
  · rw [← Real.rpow_natCast (b ^ ν) m, ← Real.rpow_mul hb.le]
    exact Real.rpow_le_rpow hb.le hup (mul_nonneg hν (Nat.cast_nonneg _))

/-- A fixed power of the strength is at most a fixed power of `H + l` for large `l`. -/
theorem rpow_le_of_large {b CL X At : ℝ} {P : ℕ} (hb : 0 ≤ b) (hup : b ≤ CL * X)
    (hCL : 1 ≤ CL) (hX : 1 ≤ X) (hAt : 0 ≤ At) (hP : At ≤ P) (hlarge : CL^P ≤ X) :
    b ^ At ≤ X^(P+1) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  calc b ^ At ≤ (CL * X) ^ At := Real.rpow_le_rpow hb hup hAt
    _ ≤ (CL * X) ^ (P : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hCL hX) hP
    _ = CL^P * X^P := by rw [Real.rpow_natCast, mul_pow]
    _ ≤ X * X^P := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hX0 _)
    _ = X^(P+1) := (pow_succ' _ _).symm

/-- Products of coordinates of the microscopic profile are integrable. -/
theorem integrable_runProfile_word {s : Schedule} (hs : s.Valid) (l : ℕ) (hl : l ≤ s.J)
    (A : Finset (Site 0 0)) (x : s.LevelSite true (Fin.last s.J))
    (μ : Measure (Cal.Run s true)) [IsFiniteMeasure μ] {m : ℕ} (c : Fin m → A × Fin s.n) :
    Integrable (fun z => ∏ j, runProfile hs l hl A x z (c j)) μ := by
  have hmeas : Measurable fun z => ∏ j, runProfile hs l hl A x z (c j) :=
    Finset.measurable_prod Finset.univ fun j _ =>
      (measurable_pi_apply (c j)).comp ((WithLp.measurable_ofLp 2 _).comp
        (measurable_runProfile hs l hl A x))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∏ _j : Fin m, s.β ^ spinNu s.n 1) (ae_of_all _ fun z => ?_)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have hβ : 0 ≤ s.β ^ spinNu s.n 1 :=
    Real.rpow_nonneg (zero_le_one.trans (hs.2.2.2.2.1.trans hs.2.2.2.2.2.1)) _
  refine (PiLp.norm_apply_le (z.X hs (levelAt s l hl) (placed s.L l x (c j).1.1))
    (c j).2).trans ?_
  unfold Run.X
  rw [norm_smul, Real.norm_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ (CalScalarLong.norm_average_spin 0 _ z.q _)

/-- Spatial means pass through a sitewise bound by finitely many averaged quantities. -/
theorem mean_le_of_sitewise {ι β γ : Type*} (D : Finset ι) (U : Finset β) (W : Finset γ)
    (F : ι → ℝ) (p : β → ι → ℝ) (g : γ → ι → ℝ) {α C κ δ₁ δ₂ : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hκ : 0 ≤ κ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hF : ∀ x ∈ D, F x ≤ α + C * (∑ u ∈ U, p u x) + κ * ∑ w ∈ W, g w x)
    (hp : ∀ u ∈ U, (∑ x ∈ D, p u x) / D.card ≤ δ₁)
    (hg : ∀ w ∈ W, (∑ x ∈ D, g w x) / D.card ≤ δ₂) :
    (∑ x ∈ D, F x) / D.card ≤ α + C * (U.card * δ₁) + κ * (W.card * δ₂) := by
  have hcard : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hR : 0 ≤ α + C * (U.card * δ₁) + κ * (W.card * δ₂) := by positivity
  rcases hcard.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact hR
  have hU : ∑ u ∈ U, ∑ x ∈ D, p u x ≤ U.card * (δ₁ * D.card) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun u hu => (div_le_iff₀ h0).mp (hp u hu)
  have hW : ∑ w ∈ W, ∑ x ∈ D, g w x ≤ W.card * (δ₂ * D.card) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun w hw => (div_le_iff₀ h0).mp (hg w hw)
  rw [div_le_iff₀ h0]
  refine (Finset.sum_le_sum hF).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := D), Finset.sum_comm (s := D)]
  have h1 := mul_le_mul_of_nonneg_left hU hC
  have h2 := mul_le_mul_of_nonneg_left hW hκ
  linarith

end SigmaModel.TiltSeparatedTrace
