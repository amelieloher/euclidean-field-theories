module

public import YMFlow.M1.Proofs.LinkRP.Coord
public import YMFlow.Lib.Misc.Misc11

/-!
# LinkRP: the family of functions of `Λ_+`, and the integrand of the gauge fixed field (note:2011-2019)
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory

variable {N : ℕ} {L : ℕ+} {h : ℕ}

theorem aq_mem_P (hL : (L : ℕ) = 2 * h) (hh : 1 ≤ h) {p : Plaq (Torus L)} (hp : p ∈ PQ L h) :
    aq h p ∈ YMFlow.LinkRP.PlusLinks L h := by
  obtain ⟨hj, hz⟩ := PQ_classify hL hp
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := links_times p
  have hL1 : 1 < (L : ℕ) := by omega
  have hb : bt p = p.1 3 + 1 := by simp [bt, hj]
  have hbv := val_succ (p.1 3) hL1
  have hlt := (p.1 3).val_lt
  rw [aq]
  by_cases hv : (p.1 3).val + 1 = h
  · rw [if_pos hv]
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq, t0, t1]
    omega
  · rw [if_neg hv]
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq, t4, t5, hb]
    split_ifs at hbv <;> omega

/-- The action of the plaquettes of `Λ_+`. -/
noncomputable def SPf (h : ℕ) (U : Field (Torus L) (SU N)) : ℝ := ∑ p ∈ PP L h, rho (hol U p)

theorem continuous_SPf : Continuous (SPf (N := N) (L := L) h) := by
  unfold SPf
  refine continuous_finsetSum _ fun p _ => (continuous_rho N).comp ?_
  unfold hol
  fun_prop

theorem dep_SPf : DependsOn (SPf (N := N) (L := L) h) (YMFlow.LinkRP.PlusLinks L h) := by
  intro U U' hU
  unfold SPf
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [Lib.Misc.hol_congr_LinkRP (U := U') fun k => hU _ (hp k)]

/-- The family of the bounded measurable functions of the links of `Λ_+`. -/
def Fam (N : ℕ) (L : ℕ+) (h : ℕ) : Set (Field (Torus L) (SU N) → ℝ) :=
  {f | Bdd f ∧ DependsOn f (YMFlow.LinkRP.PlusLinks L h)}

theorem Fam.mul {f g : Field (Torus L) (SU N) → ℝ} (hf : f ∈ Fam N L h) (hg : g ∈ Fam N L h) :
    (fun U => f U * g U) ∈ Fam N L h :=
  ⟨hf.1.mul hg.1, fun U U' hU => by
    show f U * g U = f U' * g U'
    rw [hf.2 U U' hU, hg.2 U U' hU]⟩

theorem bdd_of_continuous {f : Field (Torus L) (SU N) → ℝ} (hf : Continuous f) : Bdd f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, C, fun U => by simpa using hC U (Set.mem_univ U)⟩

/-- `a(U) = exp(-β S_+(U)) F(U)` (note:2011). -/
noncomputable def aF (β : ℝ) (F : Field (Torus L) (SU N) → ℝ) (h : ℕ) (U : Field (Torus L) (SU N)) : ℝ :=
  Real.exp (-(β * SPf h U)) * F U

theorem aF_mem {β : ℝ} {F : Field (Torus L) (SU N) → ℝ} (hFm : Measurable F)
    (hFb : ∃ C : ℝ, ∀ U, |F U| ≤ C) (hdep : DependsOn F (YMFlow.LinkRP.PlusLinks L h)) :
    aF β F h ∈ Fam N L h := by
  have h1 : Bdd fun U : Field (Torus L) (SU N) => Real.exp (-(β * SPf h U)) :=
    bdd_of_continuous (Real.continuous_exp.comp
      (continuous_neg.comp (continuous_const.mul continuous_SPf)))
  refine ⟨h1.mul ⟨hFm, hFb⟩, fun U U' hU => ?_⟩
  simp only [aF]
  rw [dep_SPf U U' hU, hdep U U' hU]

/-- The coordinate `ι` of the link `a_q`. -/
def yf (h : ℕ) (i : Plaq (Torus L) × Lib.Misc.Idx N) (U : Field (Torus L) (SU N)) : ℝ :=
  zc N i.2 (U (aq h i.1))

theorem yf_mem (hL : (L : ℕ) = 2 * h) (hh : 1 ≤ h) {i : Plaq (Torus L) × Lib.Misc.Idx N} (hi : i.1 ∈ PQ L h) :
    yf h i ∈ Fam N L h := by
  have hc : Continuous (yf (N := N) (L := L) h i) :=
    (continuous_zc N i.2).comp (continuous_apply _)
  exact ⟨bdd_of_continuous hc, fun U U' hU => by
    simp only [yf]
    rw [hU _ (aq_mem_P hL hh hi)]⟩

theorem integrand_theta (hL : (L : ℕ) = 2 * h) (hh : 1 ≤ h) (β : ℝ)
    {F : Field (Torus L) (SU N) → ℝ} (hdep : DependsOn F (YMFlow.LinkRP.PlusLinks L h))
    (U : Field (Torus L) (SU N)) :
    Real.exp (-(β * wilsonAction (Theta h U))) *
        (F (Theta h U) * F ((YMFlow.LinkRP.reflT L).pull (Theta h U))) =
      Real.exp (-(β * (PQ L h).card)) *
        (aF β F h U * aF β F h ((YMFlow.LinkRP.reflT L).pull U) *
          Real.exp (β / N * ∑ i ∈ PQ L h ×ˢ (Finset.univ : Finset (Lib.Misc.Idx N)),
            yf h i U * yf h i ((YMFlow.LinkRP.reflT L).pull U))) := by
  have e1 : F (Theta h U) = F U := hdep _ _ fun e he => Theta_of_P he
  have e2 : F ((YMFlow.LinkRP.reflT L).pull (Theta h U)) = F ((YMFlow.LinkRP.reflT L).pull U) :=
    hdep _ _ fun e he => pull_Theta_P hL U he
  have e3 : ∑ p ∈ PQ L h, rho (U (aq h p) * ((YMFlow.LinkRP.reflT L).pull U (aq h p))⁻¹) =
      (PQ L h).card - (N : ℝ)⁻¹ * ∑ i ∈ PQ L h ×ˢ (Finset.univ : Finset (Lib.Misc.Idx N)),
        yf h i U * yf h i ((YMFlow.LinkRP.reflT L).pull U) := by
    simp only [rho_mul_inv, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_product, ← Finset.mul_sum, yf]
  rw [action_theta hL hh U, e3, e1, e2]
  have e4 : -(β * (SPf h U + SPf h ((YMFlow.LinkRP.reflT L).pull U) +
      ((PQ L h).card - (N : ℝ)⁻¹ * ∑ i ∈ PQ L h ×ˢ (Finset.univ : Finset (Lib.Misc.Idx N)),
        yf h i U * yf h i ((YMFlow.LinkRP.reflT L).pull U)))) =
      -(β * (PQ L h).card) + -(β * SPf h U) + -(β * SPf h ((YMFlow.LinkRP.reflT L).pull U)) +
        β / N * ∑ i ∈ PQ L h ×ˢ (Finset.univ : Finset (Lib.Misc.Idx N)),
          yf h i U * yf h i ((YMFlow.LinkRP.reflT L).pull U) := by
    ring
  simp only [SPf] at e4
  rw [e4]
  simp only [aF, SPf, Real.exp_add]
  ring

end YMFlow.M1.LinkRP
