module

public import YMFlow.M2.Proofs.GaugeStep.Link
public import YMFlow.M2.Proofs.GaugeStep.Terms
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor38

/-!
# The link maps and the gauge identity of a term (l.gauge, helper)

* `Qm a z L c x = (a F(z_i + L_i x) - c_i)_i`, `F = lnk`; its derivatives at `0` act at each component
  separately: `(D^kQm(0)[v])_i = a D^kF(z_i)[L_i v_1, …, L_i v_k]` (`Qm_iter`).
* `term_gauge_lnk`: if `β^{-1/2}B_f = F(ψ(f.1), β^{-1/2}B⁰_f, ψ(f.tgt))` on the support of `q`, then
  `𝔯_q(B) = 𝔯_q(B⁰)` (gauge invariance with `g = exp(-ψ)`).
* `Gt_Qm`: the chart identity `G_q^{B}(Qm x) = G_q^{A}(y)` which follows.
* `fderiv_lnk_mid`: `DF(0,b,0)(0,v,0) = v`.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Local composition with affine maps -/

section Affine

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iter_comp_affine {f : E → F} (z : E) (L : X →L[ℝ] E) {r : ℝ}
    (hf : ∀ w : E, ‖w‖ < r → ContDiffAt ℝ 3 f w) (hz : ‖z‖ < r) {k : ℕ} (hk : k ≤ 3) :
    iteratedFDeriv ℝ k (fun x => f (z + L x)) 0 =
      (iteratedFDeriv ℝ k f z).compContinuousLinearMap fun _ => L := by
  set s : Set E := {y | ‖z + y‖ < r}
  have hs : IsOpen s := isOpen_lt (continuous_const.add continuous_id).norm continuous_const
  have hg : ContDiffOn ℝ 3 (fun y => f (z + y)) s := fun y hy =>
    ((hf (z + y) hy).comp y ((contDiff_const.add contDiff_id).contDiffAt)).contDiffWithinAt
  have h0 : L 0 ∈ s := by
    simp only [s, Set.mem_setOf_eq, map_zero, add_zero]
    exact hz
  have hs' : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hg hs.uniqueDiffOn hs'.uniqueDiffOn h0
    (i := k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k hs' (by exact h0),
    iteratedFDerivWithin_of_isOpen k hs h0] at h
  have e1 : (fun x => f (z + L x)) = (fun y => f (z + y)) ∘ L := rfl
  rw [e1, h, map_zero, iteratedFDeriv_comp_add_left, add_zero]

end Affine

/-! ## The link maps -/

section Qmap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Fintype ι]

/-- `x ↦ (a F(z_i + L_i x) - c_i)_i`. -/
@[expose] def Qm (a : ℝ) (z : ι → E3 N) (L : ι → X →L[ℝ] E3 N) (c : ι → Lie N) (x : X) : ι → Lie N :=
  fun i => a • lnk (z i + L i x) - c i

variable {c₁ : ℝ} (h : SUF N c₁) (a : ℝ) (z : ι → E3 N) (L : ι → X →L[ℝ] E3 N) (c : ι → Lie N)
include h

omit [Fintype ι] in
theorem Qm_comp_contDiffAt (hz : ∀ i, ‖z i‖ < c₁ / 3) (i : ι) :
    ContDiffAt ℝ 3 (fun x : X => lnk (z i + L i x)) 0 := by
  have h1 : ContDiffAt ℝ 3 lnk (z i + L i 0) := by
    rw [map_zero, add_zero]
    exact (lnk_contDiffAt h (hz i)).of_le (WithTop.coe_le_coe.2 le_top)
  exact h1.comp (f := fun x : X => z i + L i x) 0 (contDiff_const.add (L i).contDiff).contDiffAt

theorem Qm_contDiffAt (hz : ∀ i, ‖z i‖ < c₁ / 3) : ContDiffAt ℝ 3 (Qm a z L c) 0 := by
  refine contDiffAt_pi.2 fun i => ?_
  exact ((Qm_comp_contDiffAt h z L hz i).const_smul a).sub contDiffAt_const

/-- The derivatives of the link map act at each component. -/
theorem Qm_iter (hz : ∀ i, ‖z i‖ < c₁ / 3) {k : ℕ} (hk1 : k ≠ 0) (hk : k ≤ 3) (v : Fin k → X)
    (i : ι) : iteratedFDeriv ℝ k (Qm a z L c) 0 v i =
      a • iteratedFDeriv ℝ k lnk (z i) (fun j => L i (v j)) := by
  have hQ := Qm_contDiffAt h a z L c hz
  have e1 : iteratedFDeriv ℝ k (Qm a z L c) 0 v i =
      iteratedFDeriv ℝ k (fun x => Qm a z L c x i) 0 v := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Lie N) i).iteratedFDeriv_comp_left
      hQ (i := k) (by exact_mod_cast hk)
    have := congrArg (fun M => M v) this
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.proj_apply] at this
    exact this.symm
  have hci := Qm_comp_contDiffAt h z L hz i
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  rw [e1]
  simp only [Qm]
  rw [fun_iteratedFDeriv_sub_apply ((hci.const_smul a).of_le hk') contDiffAt_const,
    iteratedFDeriv_const_of_ne hk1, Pi.zero_apply, sub_zero]
  have e2 : (fun x => a • lnk (z i + L i x)) = a • fun x => lnk (z i + L i x) := rfl
  rw [e2, iteratedFDeriv_const_smul_apply (hci.of_le hk'), smul_apply,
    iter_comp_affine (z i) (L i) (fun w hw => (lnk_contDiffAt h hw).of_le (WithTop.coe_le_coe.2 le_top))
      (hz i) hk]
  rfl

omit [Fintype ι] h in
theorem Qm_zero (hc : ∀ i, c i = a • lnk (z i)) : Qm a z L c 0 = 0 := by
  funext i
  simp [Qm, hc i]

end Qmap

/-- `DF(0,b,0)(0,v,0) = v`. -/
theorem fderiv_lnk_mid {c₁ : ℝ} (h : SUF N c₁) {b : Lie N} (hb : ‖b‖ < c₁ / 3) (v : Lie N) :
    fderiv ℝ lnk ((0 : Lie N), b, (0 : Lie N)) ((0 : Lie N), v, (0 : Lie N)) = v := by
  have hc1 : 0 < c₁ := h.log.1
  set ι : Lie N →L[ℝ] E3 N := (ContinuousLinearMap.inr ℝ (Lie N) (Lie N × Lie N)).comp
    (ContinuousLinearMap.inl ℝ (Lie N) (Lie N))
  have hι : ∀ y, ι y = ((0 : Lie N), y, (0 : Lie N)) := fun y => rfl
  have hn : ‖(((0 : Lie N), b, (0 : Lie N)) : E3 N)‖ < c₁ / 3 := by
    simp only [Prod.norm_def, norm_zero]
    simp only [norm_nonneg, max_eq_left, max_eq_right]
    exact hb
  have hd : DifferentiableAt ℝ lnk (ι b) :=
    (lnk_contDiffAt h hn).differentiableAt (by simp)
  have hev : (lnk ∘ ι) =ᶠ[𝓝 b] id := by
    have : ∀ᶠ y in 𝓝 b, ‖y‖ < c₁ :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with y hy
    exact lnk_mid h hy
  have h1 := fderiv_comp b hd ι.differentiableAt
  rw [hev.fderiv_eq, fderiv_id] at h1
  have := congrArg (fun T => T v) h1
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, ι.fderiv] at this
  exact this.symm

/-! ## The gauge identity -/

/-- **Gauge identity for one term.** -/
theorem term_gauge_lnk {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ))
    {B B₀ : Field ℤ (Lie N)} (ψ : Pt ℤ → Lie N)
    (hB : ∀ f ∈ Lib.Misc.supp q, ‖((ψ f.1, β ^ (-(1 : ℝ) / 2) • B₀ f, ψ f.tgt) : E3 N)‖ < c₁ / 3 ∧
      β ^ (-(1 : ℝ) / 2) • B f = lnk (ψ f.1, β ^ (-(1 : ℝ) / 2) • B₀ f, ψ f.tgt)) :
    R.term q B = R.term q B₀ := by
  rw [Lib.Taylor.term_eq_Orbit, Lib.Taylor.term_eq_Orbit]
  set g : Gauge ℤ N := fun y => expSU (-ψ y)
  calc Lib.Taylor.termSU R q (expField (β ^ (-(1 : ℝ) / 2) • B))
      = Lib.Taylor.termSU R q (gaugeAct g (expField (β ^ (-(1 : ℝ) / 2) • B₀))) := by
        refine Lib.Taylor.termSU_dep R q fun f hf => ?_
        simp only [expField, gaugeAct, Pi.smul_apply, g]
        rw [(hB f hf).2, lnk_exp h (hB f hf).1]
        unfold prd
        rw [Lib.SUChart.expSU_neg (ψ f.tgt), inv_inv]
    _ = Lib.Taylor.termSU R q (expField (β ^ (-(1 : ℝ) / 2) • B₀)) := Lib.Taylor.termSU_gauge R q g _

/-- **The chart identity.** -/
theorem Gt_Qm {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ))
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (z : Lib.Misc.supp q → E3 N) (L : Lib.Misc.supp q → X →L[ℝ] E3 N) (Bb A : Field ℤ (Lie N)) (x : X)
    (y : Lib.Misc.supp q → Lie N) (ψ : Pt ℤ → Lie N) (hβ : β ^ (-(1 : ℝ) / 2) ≠ 0)
    (hzx : ∀ i : Lib.Misc.supp q, z i + L i x =
      (ψ (i : Link ℤ).1, β ^ (-(1 : ℝ) / 2) • (A i + y i), ψ (i : Link ℤ).tgt))
    (hn : ∀ i : Lib.Misc.supp q, ‖z i + L i x‖ < c₁ / 3) :
    Lib.Taylor.Gt R q (Lib.Misc.supp q) Bb (Qm (β ^ (-(1 : ℝ) / 2))⁻¹ z L (fun i => Bb i) x) = Lib.Taylor.Gt R q (Lib.Misc.supp q) A y := by
  unfold Lib.Taylor.Gt
  refine term_gauge_lnk h R q ψ fun f hf => ?_
  have e0 : (A + extendZero (Lib.Misc.supp q) y) f = A f + y ⟨f, hf⟩ := by
    rw [Pi.add_apply, Lib.Taylor.extendZero_of_mem _ hf]
  rw [e0]
  have e1 := hzx ⟨f, hf⟩
  refine ⟨?_, ?_⟩
  · rw [← e1]
    exact hn ⟨f, hf⟩
  · rw [Pi.add_apply, Lib.Taylor.extendZero_of_mem _ hf]
    simp only [Qm]
    rw [e1, add_sub_cancel, smul_smul, mul_inv_cancel₀ hβ, one_smul]

end YMFlow.M2.Proofs.GaugeStep
