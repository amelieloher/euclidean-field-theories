module

public import SigmaModel.Proofs.Euclid.Inverse.Form
public import SigmaModel.Proofs.Euclid.Core.SobolevCore

/-! # EuclidInverseEnergy, P2:L2493, L3597–3601.
Extend polynomial weak tests by the Sobolev core, then use coercivity. -/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace SigmaModel
namespace EuclidInverse

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}

namespace FormData

variable (D : FormData ι d)

omit [DecidableEq ι] in
private theorem compact_component (v : EuclidCoords ι d → EuclidTensor ι d j)
    (h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) v) (hc : HasCompactSupport v)
    (A : EuclidIndex ι d j) : Bg.HasPolynomialJets (fun z => v z A) := by
  let p : EuclidTensor ι d j →L[ℝ] ℝ := ContinuousLinearMap.proj A
  exact compact_polynomial (p.contDiff.comp h) (hc.comp_left (g := p) (map_zero p))

private theorem coordinate_norm (x y : Lp ℝ 2 D.law) (f : EuclidCoords ι d → ℝ)
    (h : (fun z => x z - y z) =ᵐ[D.law] f) :
    ‖x - y‖ = euclidLp D.law 2 f := by
  rw [Lp.norm_def, euclidLp]
  congr 1
  exact eLpNorm_congr_ae ((Lp.coeFn_sub x y).trans h)

private theorem approx_norm (U : JetSpace D.law j)
    (hcore : EuclidSobolevCore.Stmt) (hU : U ∈ D.graph j) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : EuclidCoords ι d → EuclidTensor ι d j,
      ∃ hv : ∀ A, Bg.HasPolynomialJets (fun z => v z A),
      let h := D.polynomial_weak v hv
      ‖U - ofJet v _ h.1 h.2.1‖ < ε := by
  obtain ⟨v, hv, hcv, hdist⟩ := hcore d j D.γ D.b D.W D.hb D.hW
    (value U) (derivative U) ((D.mem_graph U).mp hU) ε hε
  let hp := fun A => compact_component v hv hcv A
  refine ⟨v, hp, ?_⟩
  let h := D.polynomial_weak v hp
  let V := ofJet v _ h.1 h.2.1
  change ‖U - V‖ < ε
  have hn (A : EuclidIndex ι d j) :
      ‖(U - V).ofLp (Sum.inl A)‖ = euclidLp D.law 2 (fun z => value U z A - v z A) := by
    change ‖U.ofLp (Sum.inl A) - V.ofLp (Sum.inl A)‖ = _
    apply coordinate_norm
    filter_upwards [value_ofJet v _ h.1 h.2.1] with z hz
    change _ - value V z A = _
    rw [show value V z = v z from hz]
    rfl
  have hd (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
      ‖(U - V).ofLp (Sum.inr (A,c))‖ =
      euclidLp D.law 2 (fun z => derivative U z A c - Bg.coordDeriv c (fun t => v t A) z) := by
    change ‖U.ofLp (Sum.inr (A,c)) - V.ofLp (Sum.inr (A,c))‖ = _
    apply coordinate_norm
    filter_upwards [derivative_ofJet v _ h.1 h.2.1] with z hz
    change _ - derivative V z A c = _
    rw [show derivative V z = _ from hz]
    rfl
  have hsum : (∑ i, ‖(U - V).ofLp i‖) < ε := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hn, hd]
    exact hdist
  have hsq := sum_sq_le_sq_sum_of_nonneg (s := univ)
    (f := fun i => ‖(U - V).ofLp i‖) (fun _ _ => norm_nonneg _)
  rw [← PiLp.norm_sq_eq_of_L2] at hsq
  have hnon : 0 ≤ ∑ i, ‖(U - V).ofLp i‖ := by positivity
  nlinarith [norm_nonneg (U - V)]

private theorem weak_equation_poly (f u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (h : EuclidSolves D.b D.W f u du)
    (v : EuclidCoords ι d → EuclidTensor ι d j)
    (hv : ∀ A, Bg.HasPolynomialJets (fun z => v z A)) :
    let U := ofJet u du h.1.1 h.1.2.1
    let hp := D.polynomial_weak v hv
    let V := ofJet v _ hp.1 hp.2.1
    D.form j U V = D.load f h.2.1 V := by
  dsimp only
  rw [D.form_apply, D.load_apply]
  have hw := h.2.2 v hv
  refine Eq.trans (integral_congr_ae ?_) (hw.trans (integral_congr_ae ?_))
  · filter_upwards [value_ofJet u du h.1.1 h.1.2.1, derivative_ofJet u du h.1.1 h.1.2.1,
      value_ofJet v _ (D.polynomial_weak v hv).1 (D.polynomial_weak v hv).2.1,
      derivative_ofJet v _ (D.polynomial_weak v hv).1 (D.polynomial_weak v hv).2.1]
      with z hz hd hz' hd'
    simp only [hz, hd, hz', hd']
  · filter_upwards [value_ofJet v _ (D.polynomial_weak v hv).1 (D.polynomial_weak v hv).2.1]
      with z hz
    simp only [hz]

theorem weak_equation_graph (hcore : EuclidSobolevCore.Stmt)
    (f u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (h : EuclidSolves D.b D.W f u du) :
    ∀ V ∈ D.graph j, D.form j (ofJet u du h.1.1 h.1.2.1) V = D.load f h.2.1 V := by
  let U := ofJet u du h.1.1 h.1.2.1
  let S : Set (JetSpace D.law j) := {V | D.form j U V = D.load f h.2.1 V}
  have hc : IsClosed S := isClosed_eq ((D.form j U).continuous) (D.load f h.2.1).continuous
  intro V hV
  have hclosure : V ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv, hdist⟩ := D.approx_norm V hcore hV ε hε
    let hp := D.polynomial_weak v hv
    let P := ofJet v _ hp.1 hp.2.1
    exact ⟨P, D.weak_equation_poly f u du h v hv, by simpa [dist_eq_norm] using hdist⟩
  exact hc.closure_subset hclosure

private theorem load_sq (f : EuclidCoords ι d → EuclidTensor ι d j)
    (hf : ∀ A, MemLp (fun z => f z A) 2 D.law) (U : JetSpace D.law j)
    (hn : 0 ≤ D.load f hf U) :
    (D.load f hf U)^2 ≤ (∫ z, ∑ A, f z A ^ 2 ∂D.law) * D.valueNormSq U := by
  let F (A : EuclidIndex ι d j) := ‖(hf A).toLp _‖
  let G (A : EuclidIndex ι d j) := ‖U.ofLp (Sum.inl A)‖
  have hs : D.load f hf U ≤ ∑ A, F A * G A := by
    simp only [load, _root_.sum_apply, ContinuousLinearMap.comp_apply, projection_apply,
      innerSL_apply_apply]
    exact sum_le_sum fun A _ => real_inner_le_norm _ _
  have hsum : (∑ A, F A ^ 2) = ∫ z, ∑ A, f z A ^ 2 ∂D.law := by
    rw [integral_finsetSum]
    · apply sum_congr rfl fun A _ => ?_
      change ‖(hf A).toLp _‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf A).coeFn_toLp] with z hz
      simp [hz, pow_two]
    · intro A _
      simp_rw [pow_two]
      exact (hf A).integrable_mul (hf A)
  calc
    _ ≤ (∑ A, F A * G A)^2 := by gcongr
    _ ≤ (∑ A, F A ^ 2) * ∑ A, G A ^ 2 := sum_mul_sq_le_sq_mul_sq univ F G
    _ = _ := by rw [hsum]; rfl

private theorem energy_bound (hj : 0 < j) (f : EuclidCoords ι d → EuclidTensor ι d j)
    (hf : ∀ A, MemLp (fun z => f z A) 2 D.law) (U : JetSpace D.law j)
    (h : D.form j U U = D.load f hf U) :
    D.load f hf U ≤ (j * D.γ)⁻¹ * ∫ z, ∑ A, f z A ^ 2 ∂D.law := by
  have hg := D.hW.1
  have hb := D.hb
  have hjγ : 0 < (j : ℝ) * D.γ := by positivity
  have hgrad := D.gradForm_nonneg U
  have hval := D.valueNormSq_nonneg U
  have hlow := D.form_lower U
  rw [h] at hlow
  have hh : j * D.γ * D.valueNormSq U ≤ D.load f hf U :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hb.le) hgrad)) hlow
  have hn := (mul_nonneg hjγ.le hval).trans hh
  have hs : 0 ≤ ∫ z, ∑ A, f z A ^ 2 ∂D.law :=
    integral_nonneg fun z => sum_nonneg fun A _ => sq_nonneg _
  rcases hn.eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  · have hsq := D.load_sq f hf U hn
    have hl := mul_le_mul_of_nonneg_left hsq hjγ.le
    have hr := mul_le_mul_of_nonneg_left hh hs
    have he : j * D.γ * (D.load f hf U)^2 ≤
        (∫ z, ∑ A, f z A ^ 2 ∂D.law) * D.load f hf U := by
      calc
        _ ≤ _ := hl
        _ = (∫ z, ∑ A, f z A ^ 2 ∂D.law) * (j * D.γ * D.valueNormSq U) := by ring
        _ ≤ _ := hr
    have hcancel : j * D.γ * D.load f hf U ≤ ∫ z, ∑ A, f z A ^ 2 ∂D.law := by
      apply le_of_mul_le_mul_right _ hz
      simpa only [pow_two, ← mul_assoc] using he
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hjγ).2 (by simpa [mul_comm] using hcancel)

private theorem graph_unique (hj : 0 < j)
    (U U' : JetSpace D.law j) (hU : U ∈ D.graph j) (hU' : U' ∈ D.graph j)
    (h : ∀ V ∈ D.graph j, D.form j U V = D.form j U' V) : U = U' := by
  have hmem := (D.graph j).sub_mem hU hU'
  have he : D.form j (U - U') (U - U') = 0 := by
    rw [show D.form j (U - U') = D.form j U - D.form j U' from map_sub _ _ _,
      sub_apply, h _ hmem, sub_self]
  obtain ⟨c, hc, hcoer⟩ := D.form_coercive hj
  have hh := hcoer (U - U')
  rw [he] at hh
  have hz : ‖U - U'‖ = 0 := by
    by_contra hn
    have hpos : 0 < ‖U - U'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    exact (not_lt_of_ge hh) (mul_pos (mul_pos hc hpos) hpos)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem inverse_energy (hcore : EuclidSobolevCore.Stmt) (hj : 0 < j)
    (f u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (h : EuclidSolves D.b D.W f u du) :
    (∫ z, ∑ A, u z A * f z A ∂D.law) ≤
      (j * D.γ)⁻¹ * (∫ z, ∑ A, f z A ^ 2 ∂D.law) ∧
    (∀ u' du', EuclidSolves D.b D.W f u' du' →
      u =ᵐ[D.law] u' ∧ du =ᵐ[D.law] du') := by
  let U := ofJet u du h.1.1 h.1.2.1
  have hU : U ∈ D.graph j := D.graph_ofJet _ _ h.1
  have he := D.weak_equation_graph hcore f u du h
  constructor
  · have hh := D.energy_bound hj f h.2.1 U (he U hU)
    rw [D.load_apply] at hh
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hh
    filter_upwards [value_ofJet u du h.1.1 h.1.2.1] with z hz
    simp only [U, hz, mul_comm]
  · intro u' du' h'
    let U' := ofJet u' du' h'.1.1 h'.1.2.1
    have hU' : U' ∈ D.graph j := D.graph_ofJet _ _ h'.1
    have he' := D.weak_equation_graph hcore f u' du' h'
    have hEq : U = U' := D.graph_unique hj U U' hU hU' fun V hV =>
      (he V hV).trans (he' V hV).symm
    have hv : value U =ᵐ[D.law] u := value_ofJet u du h.1.1 h.1.2.1
    have hv' : value U' =ᵐ[D.law] u' := value_ofJet u' du' h'.1.1 h'.1.2.1
    have hd : derivative U =ᵐ[D.law] du := derivative_ofJet u du h.1.1 h.1.2.1
    have hd' : derivative U' =ᵐ[D.law] du' := derivative_ofJet u' du' h'.1.1 h'.1.2.1
    rw [hEq] at hv hd
    exact ⟨hv.symm.trans hv', hd.symm.trans hd'⟩

end FormData
end
end EuclidInverse

theorem EuclidInverseEnergy.proof : EuclidInverseEnergy.Stmt := by
  intro ι _ _ d j γ b W hj hb hW f u du h
  exact EuclidInverse.FormData.inverse_energy ⟨b, γ, W, hb, hW⟩ EuclidSobolevCore.proof hj f u du h

end SigmaModel
