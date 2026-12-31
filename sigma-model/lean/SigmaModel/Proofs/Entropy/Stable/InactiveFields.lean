module

public import SigmaModel.Statements.Entropy.Stable
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz

/-!
# Inactive magnetic fields

P2:L5263. An imaginary axial field at each inactive site tends to zero;
Hurwitz (L6519–6521) preserves nonvanishing on the active fields.

-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel

universe u

private theorem inactive : EntropyInactiveFields.Stmt.{u} := by
  classical
  intro d V _ F hF hS h0 z hz
  let A : Set V := {i | 0 < (z (i, 0)).im ∧
    ∑ a : Fin d, (z (i, a.succ)).im ^ 2 < (z (i, 0)).im ^ 2}
  let L : ℂ → (V × Fin (d + 1) → ℂ) → (V × Fin (d + 1) → ℂ) := fun ε w j =>
    if j.1 ∈ A then w j else if j.2 = 0 then ε else 0
  let U : Set (V × Fin (d + 1) → ℂ) := {w | ∀ i, i ∈ A →
    0 < (w (i, 0)).im ∧ ∑ a : Fin d, (w (i, a.succ)).im ^ 2 < (w (i, 0)).im ^ 2}
  have hU : IsOpen U := by
    have hi (i : V) : IsOpen {w : V × Fin (d + 1) → ℂ | 0 < (w (i, 0)).im ∧
        ∑ a : Fin d, (w (i, a.succ)).im ^ 2 < (w (i, 0)).im ^ 2} := by
      have c (j : V × Fin (d + 1)) : Continuous fun w : V × Fin (d + 1) → ℂ =>
          (w j).im :=
        Complex.continuous_im.comp (continuous_apply j)
      exact (isOpen_lt continuous_const (c _)).inter
        (isOpen_lt (continuous_finsetSum _ fun a _ => (c _).pow 2) ((c _).pow 2))
    have : U = ⋂ i : A, {w : V × Fin (d + 1) → ℂ | 0 < (w (i.1, 0)).im ∧
        ∑ a : Fin d, (w (i.1, a.succ)).im ^ 2 < (w (i.1, 0)).im ^ 2} := by
      ext w
      simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i => hi i.1
  have hLc : Continuous fun p : ℂ × (V × Fin (d + 1) → ℂ) => L p.1 p.2 := by
    refine continuous_pi fun j => ?_
    by_cases h1 : j.1 ∈ A <;> by_cases h2 : j.2 = 0 <;>
      simp only [L, h1, h2, ite_true, ite_false] <;> fun_prop
  have hLd (ε : ℂ) : Differentiable ℂ (L ε) := by
    refine differentiable_pi.2 fun j => ?_
    by_cases h1 : j.1 ∈ A <;> by_cases h2 : j.2 = 0 <;>
      simp only [L, h1, h2, ite_true, ite_false] <;> fun_prop
  let e : ℕ → ℂ := fun k => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have he : Tendsto e atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [e] using this.mul_const Complex.I
  have hlim : TendstoLocallyUniformly (fun k w => F (L (e k) w))
      (fun w => F (L 0 w)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro x
    have hc : Continuous fun p : ℂ × (V × Fin (d + 1) → ℂ) => F (L p.1 p.2) :=
      hF.continuous.comp hLc
    have h1 : Tendsto (fun y : ℕ × (V × Fin (d + 1) → ℂ) => F (L 0 y.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (F (L 0 x))) :=
      (hc.tendsto (0, x)).comp (tendsto_const_nhds.prodMk_nhds tendsto_snd)
    have h2 : Tendsto (fun y : ℕ × (V × Fin (d + 1) → ℂ) => F (L (e y.1) y.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (F (L 0 x))) :=
      (hc.tendsto (0, x)).comp ((he.comp tendsto_fst).prodMk_nhds tendsto_snd)
    exact (h1.prodMk_nhds h2).mono_right (nhds_le_uniformity _)
  have key := Bg.HurwitzTube.proof U hU (fun k w => F (L (e k) w)) (fun w => F (L 0 w))
    (fun k => hF.comp (hLd _)) hlim (Eventually.of_forall fun k w hw => hS _ fun i => ?_)
    ⟨0, by
      have : L 0 0 = 0 := by ext j; simp [L]
      simpa [this] using h0⟩ z (fun i hi => hi)
  · have : L 0 z = z := by
      ext j
      rcases hz j.1 with h | h
      · by_cases hj : j.1 ∈ A
        · simp [L, hj]
        · simp [L, hj, h j.2]
      · simp [L, show j.1 ∈ A from h]
    simpa [this] using key
  · by_cases hi : i ∈ A
    · simpa [L, hi] using hw i hi
    · have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have h1 : (L (e k) w (i, 0)).im = 1 / ((k : ℝ) + 1) := by
        simp only [L, hi, ite_false, ite_true, e]
        rw [Complex.im_ofReal_mul]
        simp
      have h2 : ∀ a : Fin d, (L (e k) w (i, a.succ)).im = 0 := by
        intro a
        simp [L, hi]
      rw [h1]
      simp only [h2]
      exact ⟨hp, by simp; positivity⟩

theorem EntropyInactiveFields.proof : EntropyInactiveFields.Stmt := inactive

end SigmaModel
