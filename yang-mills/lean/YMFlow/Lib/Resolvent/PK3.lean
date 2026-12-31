module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Resolvent.PK2

/-!
# YMFlow.Lib.Resolvent.PK3

Library subject `Resolvent`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compositions.Lead0`
- `YMFlow.M3.Proofs.Compositions.Product`
- `YMFlow.M3.Proofs.Compositions.Adjoint`
- `YMFlow.M3.Proofs.Compositions.Class`
- `YMFlow.M3.Proofs.Compositions.Sites`
- `YMFlow.M3.Proofs.Compositions.Extend`
- `YMFlow.M3.Proofs.Compositions.Closure`
- `YMFlow.M3.Proofs.Compositions.Assemble`
- `YMFlow.M3.Proofs.Compositions.Term`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}

/-- **The lead functions with `C ≥ 1`, `C_q ≥ 0` and the bounds `EBound`.** -/
theorem leadData {X : Lie N} {a : ℤ}
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (h : YMFlow.M3.Compositions.IsLeadFun X a Fl) :
    ∃ C : ℝ, ∃ Cq : ℕ → ℝ, 1 ≤ C ∧ (∀ q, 0 ≤ Cq q) ∧ ∀ o R j τ, 2 ≤ R →
      (∀ y, Commute (Matrix.of fun α β => Fl o R j τ α β y) (adMat X)) ∧ ∀ α β, ContDiff ℝ ∞ (Fl o R j τ α β) ∧
      (∀ y, enorm4 y ≤ 1 → |Fl o R j τ α β y| ≤ C * (1 + Real.log R) ^ C) ∧
      EBound ((a : ℝ) - 4 + 2 * (j : ℕ)) C R Cq (Fl o R j τ α β) := by
  obtain ⟨C, Cq, hF⟩ := h
  refine ⟨max C 1, fun q => max (Cq q) 0 * 2 ^ |C|, le_max_right _ _, fun q => by positivity,
    fun o R j τ hR => ⟨fun y => ((hF o R j τ hR).1 y).symm, fun α β => ⟨((hF o R j τ hR).2 α β).1,
      fun y hy => ?_, fun q y hy => ?_⟩⟩⟩
  · refine ((hF o R j τ hR).2 α β).2.1 y hy |>.trans ?_
    have hP := YMFlow.Lib.Taylor.one_le_one_add_log hR
    have h1 := Real.rpow_le_rpow_of_exponent_le hP (le_max_left C 1)
    have h2 : 0 ≤ (1 + Real.log R) ^ C := by positivity
    have h3 : C ≤ max C 1 := le_max_left C 1
    have h4 : 0 ≤ max C 1 := by positivity
    nlinarith
  · refine ((hF o R j τ hR).2 α β).2.2 q y hy |>.trans ?_
    have hL := one_le_logw hR y
    have hE := Real.rpow_pos_of_pos (by linarith : 0 < enorm4 y) ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
    have h1 := one_add_rpow_le hL C
    have h2 : 0 ≤ (1 + (Real.log R + Real.log (2 + enorm4 y))) ^ C := by
      have : 0 < 1 + (Real.log R + Real.log (2 + enorm4 y)) := by linarith
      positivity
    calc Cq q * enorm4 y ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
          (1 + Real.log R + Real.log (2 + enorm4 y)) ^ C
        ≤ max (Cq q) 0 * enorm4 y ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
          (1 + (Real.log R + Real.log (2 + enorm4 y))) ^ C := by
          rw [← add_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le) (by
            rw [add_assoc]; exact h2)
      _ ≤ max (Cq q) 0 * enorm4 y ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
          (2 ^ |C| * (Real.log R + Real.log (2 + enorm4 y)) ^ (max C 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}
variable {b : ℕ} {κ κ' : JSpace}

/-- The values `|s| φ(x) F_i(x)`, `x` the displacement. -/
def lamC (φ : (Dir → ℝ) → ℝ) (b : ℕ) (κ κ' : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) :
    TKer N κ.Ty κ'.Ty := fun j s s' => Matrix.of fun α β =>
  κ.len b s * (φ ((κ.sites b).pos s - (κ'.sites b).pos s') *
    Fl (κ.dir s) R j (κ'.typ b s') α β ((κ.sites b).pos s - (κ'.sites b).pos s'))

theorem commute_lamC {X : Lie N} (φ : (Dir → ℝ) → ℝ)
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} {R : ℝ}
    (hc : ∀ o j τ y, Commute (Matrix.of fun α β => Fl o R j τ α β y) (adMat X)) (j : Fin 3) (s : κ.Ty)
    (s' : κ'.Ty) : Commute (lamC φ b κ κ' Fl R j s s') (adMat X) := by
  have e : lamC φ b κ κ' Fl R j s s' = (κ.len b s * φ ((κ.sites b).pos s - (κ'.sites b).pos s')) •
      Matrix.of fun α β => Fl (κ.dir s) R j (κ'.typ b s') α β ((κ.sites b).pos s - (κ'.sites b).pos s') := by
    funext α β
    simp only [lamC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact (hc _ _ _ _).smul_left _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}

theorem ebound_const_mul {e C R : ℝ} {Cq : ℕ → ℝ} {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : EBound e C R Cq f) {c : ℝ} (hc : |c| ≤ 1) : EBound e C R Cq (fun v => c * f v) := by
  intro q v hv
  have e : (fun v => c * f v) = fun v => c • f v := rfl
  rw [e, iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs]
  have := hb q v hv
  have := norm_nonneg (iteratedFDeriv ℝ q f v)
  nlinarith [abs_nonneg c]

/-- **The class of a kernel whose values in transport frames are functions of the types and the displacement.** -/
theorem isClassO_of_fc {X : Lie N} {b : ℕ} {κ κ' : JSpace} (a : ℤ) (K : ℝ → TKer N κ.Ty κ'.Ty)
    (hcomm : ∀ R : ℝ, 2 ≤ R → (K R).CommMagnetic X (κ.sites b) (κ'.sites b) ∧ (K R).CommColourX X)
    (Φ : ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N →
      (Dir → ℝ) → ℝ) (C : ℝ) (Cq : Fin 3 → ℕ → ℝ) (hCq : ∀ j q, 0 ≤ Cq j q)
    (hrep : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β, YMFlow.Lib.Taylor.fc X (κ.sites b) (κ'.sites b) (K R) j s s' α β =
      Φ R j (κ.typ b s) (κ'.typ b s') α β ((κ.sites b).pos s - (κ'.sites b).pos s'))
    (hΦ : ∀ R : ℝ, 2 ≤ R → ∀ j τ τ' α β, ContDiff ℝ ∞ (Φ R j τ τ' α β) ∧
      (∀ v, enorm4 v ≤ 1 → |Φ R j τ τ' α β v| ≤ C * (1 + Real.log R) ^ C) ∧
      EBound ((a : ℝ) - 4 + 2 * (j : ℕ)) C R (Cq j) (Φ R j τ τ' α β)) :
    IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a K := by
  refine ⟨hcomm, C, fun q => ∑ j, Cq j q, Φ, fun R hR j => ⟨fun s s' α β hs => ?_, fun s s' α β hs => ?_,
    fun τ τ' α β => ⟨(hΦ R hR j τ τ' α β).1, fun q x hx => ?_⟩⟩⟩
  · have e := hrep R hR j s s' α β
    simp only [YMFlow.Lib.Taylor.fc, YMFlow.Lib.Taylor.tcM_Scaling] at e
    rw [e]
    exact (hΦ R hR j _ _ α β).2.1 _ hs
  · have e := hrep R hR j s s' α β
    simp only [YMFlow.Lib.Taylor.fc, YMFlow.Lib.Taylor.tcM_Scaling] at e
    exact e
  · refine ((hΦ R hR j τ τ' α β).2.2 q x hx).trans ?_
    have hL := one_le_logw hR x
    have hE := Real.rpow_pos_of_pos (by linarith : 0 < enorm4 x) ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
    have hL' : 0 ≤ (Real.log R + Real.log (2 + enorm4 x)) ^ C := Real.rpow_nonneg (by linarith) C
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE.le) hL'
    exact Finset.single_le_sum (f := fun j => Cq j q) (fun j _ => hCq j q) (Finset.mem_univ j)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open YMFlow
variable {N : ℕ} {S S₀ S' : Type}

/-- The coefficient of the product of the three transports. -/
def sig (x y z : Dir → ℝ) : ℝ := YMFlow.Lib.Misc.kU z x + YMFlow.Lib.Misc.kU x y + YMFlow.Lib.Misc.kU y z

theorem sig_eq (x y z : Dir → ℝ) :
    sig x y z = (1 / 2 : ℝ) * ((x - y) 0 * (x - z) 1 - (x - z) 0 * (x - y) 1) := by
  simp only [sig, YMFlow.Lib.Misc.kU, Pi.sub_apply]
  ring

theorem tcM_mul3 {M M' : ℝ → LieEnd N} (h : YMFlow.Lib.Taylor.SmM M) (h' : YMFlow.Lib.Taylor.SmM M') (j : Fin 3) :
    YMFlow.Lib.Taylor.tcM_Scaling j (fun t => M t * M' t) =
      ∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = j then YMFlow.Lib.Taylor.tcM_Scaling a M * YMFlow.Lib.Taylor.tcM_Scaling c M' else 0 := by
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling h h' (by omega)]
  fin_cases j <;> simp [Finset.sum_range_succ, Fin.sum_univ_three]

theorem tcM_mul_three {M₁ M₂ M₃ : ℝ → LieEnd N} (h₁ : YMFlow.Lib.Taylor.SmM M₁) (h₂ : YMFlow.Lib.Taylor.SmM M₂) (h₃ : YMFlow.Lib.Taylor.SmM M₃) (j : Fin 3) :
    YMFlow.Lib.Taylor.tcM_Scaling j (fun t => M₁ t * M₂ t * M₃ t) =
      ∑ m : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3,
                           if (m : ℕ) + a + c = j then YMFlow.Lib.Taylor.tcM_Scaling m M₁ * YMFlow.Lib.Taylor.tcM_Scaling a M₂ * YMFlow.Lib.Taylor.tcM_Scaling c M₃ else 0 := by
  rw [tcM_mul3 (h₁.mul h₂) h₃ j]
  have e : ∀ a : Fin 3, YMFlow.Lib.Taylor.tcM_Scaling a (fun t => M₁ t * M₂ t) =
      ∑ m : Fin 3, ∑ a' : Fin 3, if (m : ℕ) + a' = a then YMFlow.Lib.Taylor.tcM_Scaling m M₁ * YMFlow.Lib.Taylor.tcM_Scaling a' M₂ else 0 :=
    fun a => tcM_mul3 h₁ h₂ a
  simp only [e]
  fin_cases j <;> simp [Fin.sum_univ_three, Matrix.add_mul] <;> abel

theorem smM_ex' (X : Lie N) (σ : ℝ) : YMFlow.Lib.Taylor.SmM (fun t => YMFlow.Lib.SUChart.ex (adMat X) (σ * t)) := YMFlow.Lib.Taylor.smM_ex _ σ

theorem commute_frame {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {K : TKer N S S'} (hC : K.CommColourX X)
    (t : ℝ) (s : S) (s' : S') : Commute (K.frame X dS dS' t s s') (adMat X) := by
  simp only [TKer.frame]
  exact ((YMFlow.Lib.Torus.commute_Upsilon (Commute.refl (adMat X)) t _ _).symm).mul_left (YMFlow.Lib.Torus.commute_eval hC t s s')

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow Matrix
variable {N : ℕ} {S S' S₀ : Type}

theorem frame_adj {X : Lie N} (dS : SiteData S) (dS' : SiteData S') {K : TKer N S S'} (hC : K.CommColourX X)
    (t : ℝ) (s : S) (s' : S') : K.adj.frame X dS' dS t s' s = (K.frame X dS dS' t s s')ᵀ := by
  have hc : Commute (K.frame X dS dS' t s s')ᵀ (adMat X) := commute_transpose (commute_frame hC t s s')
  have h1 : K.adj.frame X dS' dS t s' s = Upsilon X t (dS.pos s) (dS'.pos s') * (K.eval t s s')ᵀ := by
    simp only [TKer.frame, eval_adj]
  rw [h1, YMFlow.Lib.SUChart.eval_eq_frame X dS dS' K t s s', Matrix.transpose_mul, YMFlow.Lib.Misc.Upsilon_transpose, ← Matrix.mul_assoc,
    ← (YMFlow.Lib.Torus.commute_Upsilon hc t _ _).eq, Matrix.mul_assoc, YMFlow.Lib.SUChart.Upsilon_inv, Matrix.mul_one]

theorem taylorCoeff_frame_adj {X : Lie N} (dS : SiteData S) (dS' : SiteData S') {K : TKer N S S'}
    (hC : K.CommColourX X) (j : ℕ) (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => K.adj.frame X dS' dS t s' s α β) = taylorCoeff j (fun t => K.frame X dS dS' t s s' β α) := by
  simp only [frame_adj dS dS' hC, Matrix.transpose_apply]

theorem fc_adj {X : Lie N} (dS : SiteData S) (dS' : SiteData S') {K : TKer N S S'} (hC : K.CommColourX X)
    (j : ℕ) (s : S) (s' : S') : YMFlow.Lib.Taylor.fc X dS' dS K.adj j s' s = (YMFlow.Lib.Taylor.fc X dS dS' K j s s')ᵀ := by
  funext α β
  simp only [YMFlow.Lib.Taylor.fc, YMFlow.Lib.Taylor.tcM_Scaling, Matrix.transpose_apply]
  exact taylorCoeff_frame_adj dS dS' hC j s s' α β

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open YMFlow
variable {N : ℕ} {S S₀ S' : Type}

/-- **The product of the transports.** -/
theorem frame_mul_eq {X : Lie N} {dS : SiteData S} {dS₀ : SiteData S₀} {dS' : SiteData S'} {J : TKer N S S₀}
    (hJC : J.CommColourX X) (F : TKer N S₀ S') (t : ℝ) (s : S) (s' : S₀) (s'' : S') :
    Upsilon X t (dS'.pos s'') (dS.pos s) * J.eval t s s' * F.eval t s' s'' =
      YMFlow.Lib.SUChart.ex (adMat X) (sig (dS.pos s) (dS₀.pos s') (dS'.pos s'') * t) * J.frame X dS dS₀ t s s' *
        F.frame X dS₀ dS' t s' s'' := by
  rw [YMFlow.Lib.SUChart.eval_eq_frame X dS dS₀ J, YMFlow.Lib.SUChart.eval_eq_frame X dS₀ dS' F]
  have hc : Commute (J.frame X dS dS₀ t s s') (Upsilon X t (dS₀.pos s') (dS'.pos s'')) :=
    YMFlow.Lib.Torus.commute_Upsilon (commute_frame hJC t s s') t _ _
  have hE : YMFlow.Lib.SUChart.ex (adMat X) (sig (dS.pos s) (dS₀.pos s') (dS'.pos s'') * t) =
      Upsilon X t (dS'.pos s'') (dS.pos s) * Upsilon X t (dS.pos s) (dS₀.pos s') *
        Upsilon X t (dS₀.pos s') (dS'.pos s'') := by
    simp only [YMFlow.Lib.SUChart.Upsilon_eq, sig, add_mul, YMFlow.Lib.SUChart.ex_add]
  rw [hE]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (J.frame X dS dS₀ t s s') (Upsilon X t _ _), hc.eq, Matrix.mul_assoc]

/-- The pointwise identity behind the product formula. -/
theorem pointwise {X : Lie N} {dS : SiteData S} {dS₀ : SiteData S₀} {dS' : SiteData S'} {J : TKer N S S₀}
    (hJC : J.CommColourX X) (F : TKer N S₀ S') (j : Fin 3) (s : S) (s' : S₀) (s'' : S') :
    (∑ k : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, if (k : ℕ) + a + c = j then
        YMFlow.Lib.Taylor.tcM_Scaling k (fun t => Upsilon X t (dS'.pos s'') (dS.pos s)) * J a s s' * F c s' s'' else 0) =
      ∑ m : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, if (m : ℕ) + a + c = j then
        sig (dS.pos s) (dS₀.pos s') (dS'.pos s'') ^ (m : ℕ) •
          (YMFlow.Lib.Misc.Am X m * YMFlow.Lib.Taylor.fc X dS dS₀ J a s s' * YMFlow.Lib.Taylor.fc X dS₀ dS' F c s' s'') else 0 := by
  have h1 := tcM_mul_three (YMFlow.Lib.Taylor.smM_Upsilon X (dS'.pos s'') (dS.pos s)) (YMFlow.Lib.Taylor.smM_eval J s s') (YMFlow.Lib.Taylor.smM_eval F s' s'') j
  have h2 := tcM_mul_three (smM_ex' X (sig (dS.pos s) (dS₀.pos s') (dS'.pos s'')))
    (YMFlow.Lib.Taylor.smM_frame X dS dS₀ J s s') (YMFlow.Lib.Taylor.smM_frame X dS₀ dS' F s' s'') j
  simp only [YMFlow.Lib.Taylor.tcM_eval_Scaling] at h1
  simp only [funext (frame_mul_eq (dS := dS) (dS₀ := dS₀) (dS' := dS') hJC F · s s' s'')] at h1
  rw [← h1, h2]
  simp only [YMFlow.Lib.Misc.tcM_ex_mul, YMFlow.Lib.Taylor.fc, Matrix.smul_mul]

/-- `MulSummable` gives summable matrix products. -/
theorem summable_mul_of {J : TKer N S S₀} {F : TKer N S₀ S'} (hs : J.MulSummable F) (a c : Fin 3) (s : S)
    (s'' : S') : Summable fun s' => J a s s' * F c s' s'' := by
  refine Pi.summable.mpr fun α => Pi.summable.mpr fun β => ?_
  exact hs a c s s'' α β

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' S₀ : Type}

/-- **`J(A + B) = JA + JB`.** -/
theorem mul_add_ker {J : TKer N S S₀} {A B : TKer N S₀ S'} (hA : J.MulSummable A) (hB : J.MulSummable B) :
    J.mul (A + B) = J.mul A + J.mul B := by
  funext n s s''
  simp only [TKer.mul, Pi.add_apply, Matrix.mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact (summable_mul_of hA a b s s'').tsum_add (summable_mul_of hB a b s s'')
  · simp

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open YMFlow
variable {N : ℕ} {S S₀ S' : Type}

/-- **The product formula in transport frames.** -/
theorem fc_mul {X : Lie N} {dS : SiteData S} {dS₀ : SiteData S₀} {dS' : SiteData S'} {J : TKer N S S₀}
    {F : TKer N S₀ S'} (hJC : J.CommColourX X) (hs : J.MulSummable F) (j : Fin 3) (s : S) (s'' : S') :
    YMFlow.Lib.Taylor.fc X dS dS' (J.mul F) j s s'' = ∑' s' : S₀, ∑ m : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3,
      if (m : ℕ) + a + c = j then
        sig (dS.pos s) (dS₀.pos s') (dS'.pos s'') ^ (m : ℕ) •
          (YMFlow.Lib.Misc.Am X m * YMFlow.Lib.Taylor.fc X dS dS₀ J a s s' * YMFlow.Lib.Taylor.fc X dS₀ dS' F c s' s'') else 0 := by
  simp only [← pointwise (dS := dS) (dS₀ := dS₀) (dS' := dS') hJC F j s _ s'']
  have hsum : ∀ (k a c : Fin 3), Summable fun s' => if (k : ℕ) + a + c = j then
      YMFlow.Lib.Taylor.tcM_Scaling k (fun t => Upsilon X t (dS'.pos s'') (dS.pos s)) * J a s s' * F c s' s'' else 0 := by
    intro k a c
    split_ifs
    · simp only [Matrix.mul_assoc]
      exact (summable_mul_of hs a c s s'').mul_left _
    · exact summable_zero
  have hR : (∑' s' : S₀, ∑ k : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, if (k : ℕ) + a + c = j then
      YMFlow.Lib.Taylor.tcM_Scaling k (fun t => Upsilon X t (dS'.pos s'') (dS.pos s)) * J a s s' * F c s' s'' else 0) =
      ∑ k : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, if (k : ℕ) + a + c = j then
        YMFlow.Lib.Taylor.tcM_Scaling k (fun t => Upsilon X t (dS'.pos s'') (dS.pos s)) * ∑' s', J a s s' * F c s' s'' else 0 := by
    rw [Summable.tsum_finsetSum fun k _ => summable_sum fun a _ => summable_sum fun c _ => hsum k a c]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun c _ => hsum k a c]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun c _ => hsum k a c]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp only [Matrix.mul_assoc]
      exact Summable.tsum_mul_left _ (summable_mul_of hs a c s s'')
    · exact tsum_zero
  rw [hR]
  simp only [YMFlow.Lib.Taylor.fc, TKer.frame]
  rw [tcM_mul3 (YMFlow.Lib.Taylor.smM_Upsilon X _ _) (YMFlow.Lib.Taylor.smM_eval _ s s'') j]
  simp only [YMFlow.Lib.Taylor.tcM_eval_Scaling, TKer.mul]
  fin_cases j <;> simp [Fin.sum_univ_three, Matrix.mul_add]

theorem commColourX_mul {X : Lie N} {J : TKer N S S₀} {F : TKer N S₀ S'} (hJ : J.CommColourX X)
    (hF : F.CommColourX X) (hs : J.MulSummable F) : (J.mul F).CommColourX X := by
  intro n s s''
  simp only [TKer.mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [← Summable.tsum_mul_left _ (summable_mul_of hs a c s s''),
      ← Summable.tsum_mul_right _ (summable_mul_of hs a c s s'')]
    congr 1
    funext s'
    rw [← Matrix.mul_assoc, hJ a s s', Matrix.mul_assoc, hF c s' s'', Matrix.mul_assoc]
  · simp

theorem sig_shift (x y z v : Dir → ℝ) : sig (x + v) (y + v) (z + v) = sig x y z := by
  simp only [sig_eq, add_sub_add_right_eq_sub]

theorem fc_shift {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : YMFlow.Lib.Torus.ShiftPos dS) (hp' : YMFlow.Lib.Torus.ShiftPos dS')
    {K : TKer N S S'} (hM : K.CommMagnetic X dS dS') (hC : K.CommColourX X) (u : Pt ℤ) (s : S) (s' : S')
    (j : Fin 3) : YMFlow.Lib.Taylor.fc X dS dS' K j (dS.shift u s) (dS'.shift u s') = YMFlow.Lib.Taylor.fc X dS dS' K j s s' :=
  YMFlow.Lib.Torus.tcM_frame_shift hp hp' hM hC u s s' (by omega)

/-- **The frames of a product are shift invariant.** -/
theorem fc_mul_shift {X : Lie N} {dS : SiteData S} {dS₀ : SiteData S₀} {dS' : SiteData S'} (hp : YMFlow.Lib.Torus.ShiftPos dS)
    (hp₀ : YMFlow.Lib.Torus.ShiftPos dS₀) (hp' : YMFlow.Lib.Torus.ShiftPos dS') {J : TKer N S S₀} {F : TKer N S₀ S'} (hJM : J.CommMagnetic X dS dS₀)
    (hJC : J.CommColourX X) (hFM : F.CommMagnetic X dS₀ dS') (hFC : F.CommColourX X) (hs : J.MulSummable F)
    (u : Pt ℤ) (e : S₀ ≃ S₀) (he : ∀ s', e s' = dS₀.shift u s') (j : Fin 3) (s : S) (s'' : S') :
    YMFlow.Lib.Taylor.fc X dS dS' (J.mul F) j (dS.shift u s) (dS'.shift u s'') = YMFlow.Lib.Taylor.fc X dS dS' (J.mul F) j s s'' := by
  rw [fc_mul (dS₀ := dS₀) hJC hs, fc_mul (dS₀ := dS₀) hJC hs, ← e.tsum_eq]
  refine tsum_congr fun s' => ?_
  rw [he, hp u s, hp₀ u s', hp' u s'', sig_shift]
  simp only [fc_shift hp hp₀ hJM hJC, fc_shift hp₀ hp' hFM hFC]

/-- The truncated frame polynomial. -/
def frPoly (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') : ℝ → S → S' → LieEnd N :=
  fun t s s' => ∑ j : Fin 3, (t ^ (j : ℕ)) • YMFlow.Lib.Taylor.fc X dS dS' K j s s'

theorem smM_frPoly (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (s : S) (s' : S') :
    YMFlow.Lib.Taylor.SmM (fun t => frPoly X dS dS' K t s s') := fun a c => by
  simp only [frPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun n _ => (contDiff_id.pow _).mul contDiff_const

theorem tcM_frPoly (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (s : S) (s' : S')
    (k : Fin 3) : YMFlow.Lib.Taylor.tcM_Scaling k (fun t => frPoly X dS dS' K t s s') = YMFlow.Lib.Taylor.fc X dS dS' K k s s' := by
  have := YMFlow.Lib.Taylor.tcM_eval_Scaling (fun j => YMFlow.Lib.Taylor.fc X dS dS' K j) s s' k
  simpa only [TKer.eval, frPoly] using this

theorem ofFrame_frPoly (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') :
    TKer.ofFrame X dS dS' (frPoly X dS dS' K) = K := by
  funext n s s'
  have hn : (n : ℕ) ≤ 2 := by omega
  have h1 : YMFlow.Lib.Taylor.tcM_Scaling n (fun t => Upsilon X t (dS.pos s) (dS'.pos s') * frPoly X dS dS' K t s s') =
      YMFlow.Lib.Taylor.tcM_Scaling n (fun t => Upsilon X t (dS.pos s) (dS'.pos s') * K.frame X dS dS' t s s') := by
    refine YMFlow.Lib.Taylor.tcM_mul_congr_right (YMFlow.Lib.Taylor.smM_Upsilon X _ _) (smM_frPoly X dS dS' K s s') (YMFlow.Lib.Taylor.smM_frame X dS dS' K s s') hn
      fun k hk => ?_
    have := tcM_frPoly X dS dS' K s s' ⟨k, by omega⟩
    simp only at this
    rw [this]
    rfl
  rw [YMFlow.Lib.Taylor.ofFrame_apply, h1]
  simp only [← YMFlow.Lib.SUChart.eval_eq_frame]
  exact YMFlow.Lib.Taylor.tcM_eval_Scaling K s s' n

/-- **Shift invariant frames give the magnetic translations.** -/
theorem commMagnetic_of_fc {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : YMFlow.Lib.Torus.ShiftPos dS)
    (hp' : YMFlow.Lib.Torus.ShiftPos dS') {K : TKer N S S'} (hC : K.CommColourX X)
    (hinv : ∀ (j : Fin 3) (u : Pt ℤ) (s : S) (s' : S'), YMFlow.Lib.Taylor.fc X dS dS' K j (dS.shift u s) (dS'.shift u s') =
      YMFlow.Lib.Taylor.fc X dS dS' K j s s') : K.CommMagnetic X dS dS' := by
  rw [← ofFrame_frPoly X dS dS' K]
  refine YMFlow.Lib.Torus.commMagnetic_ofFrame hp hp' (smM_frPoly X dS dS' K) (fun t s s' => ?_) (fun t u s s' => ?_)
  · simp only [frPoly]
    refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
    have hn : (j : ℕ) ≤ 2 := by omega
    simp only [YMFlow.Lib.Taylor.fc]
    rw [commute_iff_eq, ← YMFlow.Lib.Taylor.tcM_mul_const (YMFlow.Lib.Taylor.smM_frame X dS dS' K s s') _ hn,
      ← YMFlow.Lib.Taylor.tcM_const_mul _ (YMFlow.Lib.Taylor.smM_frame X dS dS' K s s') hn]
    congr 1
    funext t
    exact (commute_frame hC t s s').eq
  · simp only [frPoly, hinv]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow Matrix
variable {N : ℕ} {S S' S₀ : Type}

theorem commMagnetic_adj {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : YMFlow.Lib.Torus.ShiftPos dS)
    (hp' : YMFlow.Lib.Torus.ShiftPos dS') {K : TKer N S S'} (hM : K.CommMagnetic X dS dS') (hC : K.CommColourX X) :
    K.adj.CommMagnetic X dS' dS := by
  refine commMagnetic_of_fc hp' hp (commColourX_adj hC) fun j u s' s => ?_
  rw [fc_adj dS dS' hC, fc_adj dS dS' hC, fc_shift hp hp' hM hC u s s' j]

/-- **`adj` preserves the classes.** -/
theorem isClassO_adj {T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : YMFlow.Lib.Torus.ShiftPos dS)
    (hp' : YMFlow.Lib.Torus.ShiftPos dS') {typ : S → T} {typ' : S' → T'} {a : ℤ} {F : ℝ → TKer N S S'}
    (hF : IsClassO X dS dS' typ typ' a F) : IsClassO X dS' dS typ' typ a (fun R => (F R).adj) := by
  obtain ⟨hc, C, Cq, Fn, hd⟩ := hF
  refine ⟨fun R hR => ⟨commMagnetic_adj hp hp' (hc R hR).1 (hc R hR).2, commColourX_adj (hc R hR).2⟩, C, Cq,
    fun R j τ' τ α β v => Fn R j τ τ' β α (-v), fun R hR j => ?_⟩
  obtain ⟨n, e, d⟩ := hd R hR j
  have hpos : ∀ s s', dS'.pos s' - dS.pos s = -(dS.pos s - dS'.pos s') := fun s s' => (neg_sub _ _).symm
  refine ⟨fun s' s α β hs => ?_, fun s' s α β hs => ?_, fun τ' τ α β => ⟨(d τ τ' β α).1.comp contDiff_neg,
    fun q x hx => ?_⟩⟩
  · rw [taylorCoeff_frame_adj dS dS' (hc R hR).2]
    rw [hpos, YMFlow.Lib.Taylor.enorm4_neg] at hs
    exact n s s' β α hs
  · rw [taylorCoeff_frame_adj dS dS' (hc R hR).2]
    rw [hpos, YMFlow.Lib.Taylor.enorm4_neg] at hs
    rw [e s s' β α hs]
    simp only [hpos, neg_neg]
  · rw [norm_iteratedFDeriv_neg]
    have := (d τ τ' β α).2 q (-x) (by rwa [YMFlow.Lib.Taylor.enorm4_neg])
    rwa [YMFlow.Lib.Taylor.enorm4_neg] at this

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {b : ℕ}

theorem pos_shift (κ : JSpace) (hb : 1 ≤ b) (u : Pt ℤ) (s : κ.Ty) :
    (κ.sites b).pos ((κ.sites b).shift u s) = (κ.sites b).pos s + ptR u := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    positivity
  have hf : ∀ e : Link ℤ, (fineLinkSites b).pos ((fineLinkSites b).shift u e) = (fineLinkSites b).pos e + ptR u := by
    intro e
    change (b : ℝ)⁻¹ • midpt (e.1 + coarseZ b u, e.2) = (b : ℝ)⁻¹ • midpt e + ptR u
    rw [YMFlow.Lib.Misc.midpt_shift, YMFlow.Lib.Misc.ptR_coarseZ, smul_add, smul_smul, inv_mul_cancel₀ hb0, one_smul]
  cases κ with
  | joint =>
    cases s with
    | inl e => exact hf e
    | inr e => exact YMFlow.Lib.Misc.midpt_shift e u
  | fineL => exact hf s
  | coarseL => exact YMFlow.Lib.Misc.midpt_shift s u
  | fineP =>
    change (b : ℝ)⁻¹ • ptR (s + coarseZ b u) = (b : ℝ)⁻¹ • ptR s + ptR u
    rw [YMFlow.Lib.Misc.ptR_add, YMFlow.Lib.Misc.ptR_coarseZ, smul_add, smul_smul, inv_mul_cancel₀ hb0, one_smul]
  | coarseP => exact YMFlow.Lib.Misc.ptR_add s u

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ}

theorem pos_sub_shift (κ₀ κ' : JSpace) {b : ℕ} (hb : 1 ≤ b) (s' : κ₀.Ty) (r : κ'.Ty) (k : Pt ℤ) :
    (κ₀.sites b).pos s' - (κ'.sites b).pos ((κ'.sites b).shift k r) =
      (κ₀.sites b).pos s' - (κ'.sites b).pos r - ptR k := by
  rw [pos_shift κ' hb]; abel

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}
variable {b : ℕ} {κ κ' : JSpace}

theorem commMagnetic_leadK {X : Lie N} (hb : 1 ≤ b) (Λ : TKer N κ.Ty κ'.Ty)
    (hc : ∀ j s s', Commute (Λ j s s') (adMat X))
    (hinv : ∀ j u s s', Λ j ((κ.sites b).shift u s) ((κ'.sites b).shift u s') = Λ j s s') :
    (leadK X b κ κ' Λ).CommMagnetic X (κ.sites b) (κ'.sites b) := by
  rw [leadK_eq]
  refine YMFlow.Lib.Torus.commMagnetic_ofFrame (pos_shift κ hb) (pos_shift κ' hb) (fun s s' => YMFlow.Lib.Taylor.smM_eval Λ s s')
    (fun t s s' => YMFlow.Lib.Torus.commute_eval (fun n s s' => (hc n s s').symm.eq) t s s') fun t u s s' => ?_
  simp only [TKer.eval, hinv]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {b : ℕ}

theorem shift_add (κ : JSpace) (u v : Pt ℤ) (s : κ.Ty) :
    (κ.sites b).shift u ((κ.sites b).shift v s) = (κ.sites b).shift (u + v) s := by
  cases κ with
  | joint =>
    cases s with
    | inl e =>
      change Sum.inl ((e.1 + coarseZ b v) + coarseZ b u, e.2) = Sum.inl (e.1 + coarseZ b (u + v), e.2)
      rw [YMFlow.Lib.Misc.coarseZ_add, add_comm (coarseZ b u), add_assoc]
    | inr e =>
      change Sum.inr ((e.1 + v) + u, e.2) = Sum.inr (e.1 + (u + v), e.2)
      rw [add_comm u, add_assoc]
  | fineL =>
    change ((s.1 + coarseZ b v) + coarseZ b u, s.2) = (s.1 + coarseZ b (u + v), s.2)
    rw [YMFlow.Lib.Misc.coarseZ_add, add_comm (coarseZ b u), add_assoc]
  | coarseL =>
    change ((s.1 + v) + u, s.2) = (s.1 + (u + v), s.2)
    rw [add_comm u, add_assoc]
  | fineP =>
    change (s + coarseZ b v) + coarseZ b u = s + coarseZ b (u + v)
    rw [YMFlow.Lib.Misc.coarseZ_add, add_comm (coarseZ b u), add_assoc]
  | coarseP =>
    change (s + v) + u = s + (u + v)
    rw [add_comm u, add_assoc]

theorem shift_zero (κ : JSpace) (s : κ.Ty) : (κ.sites b).shift 0 s = s := by
  cases κ with
  | joint =>
    cases s with
    | inl e =>
      change Sum.inl (e.1 + coarseZ b 0, e.2) = Sum.inl e
      rw [YMFlow.Lib.LatticeSym.pdist_coarse_zero, add_zero]
    | inr e =>
      change Sum.inr (e.1 + 0, e.2) = Sum.inr e
      rw [add_zero]
  | fineL =>
    change (s.1 + coarseZ b 0, s.2) = s
    rw [YMFlow.Lib.LatticeSym.pdist_coarse_zero, add_zero]
  | coarseL =>
    change (s.1 + 0, s.2) = s
    rw [add_zero]
  | fineP =>
    change s + coarseZ b 0 = s
    rw [YMFlow.Lib.LatticeSym.pdist_coarse_zero, add_zero]
  | coarseP =>
    change s + 0 = s
    rw [add_zero]

/-- The coarse translation by `u` as an equivalence. -/
def shiftEquiv (κ : JSpace) (b : ℕ) (u : Pt ℤ) : κ.Ty ≃ κ.Ty where
  toFun := (κ.sites b).shift u
  invFun := (κ.sites b).shift (-u)
  left_inv s := by
    rw [shift_add, neg_add_cancel, shift_zero]
  right_inv s := by
    rw [shift_add, add_neg_cancel, shift_zero]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ}

/-- **The symmetries of a product.** -/
theorem comm_mul {X : Lie N} {b : ℕ} (hb : 1 ≤ b) {κ κ₀ κ' : JSpace} {J : TKer N κ.Ty κ₀.Ty}
    {F : TKer N κ₀.Ty κ'.Ty} (hJM : J.CommMagnetic X (κ.sites b) (κ₀.sites b)) (hJC : J.CommColourX X)
    (hFM : F.CommMagnetic X (κ₀.sites b) (κ'.sites b)) (hFC : F.CommColourX X) (hs : J.MulSummable F) :
    (J.mul F).CommMagnetic X (κ.sites b) (κ'.sites b) ∧ (J.mul F).CommColourX X := by
  have hC := commColourX_mul hJC hFC hs
  refine ⟨commMagnetic_of_fc (pos_shift κ hb) (pos_shift κ' hb) hC fun j u s s'' => ?_, hC⟩
  exact fc_mul_shift (pos_shift κ hb) (pos_shift κ₀ hb) (pos_shift κ' hb) hJM hJC hFM hFC hs u
    (shiftEquiv κ₀ b u) (fun _ => rfl) j s s''

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {b : ℕ}

theorem cellOffZ_shift (x u : Pt ℤ) : cellOffZ b (x + coarseZ b u) = cellOffZ b x := by
  funext i
  simp only [cellOffZ, coarseZ, Pi.add_apply]
  exact Int.add_mul_emod_self_left (x i) (b : ℤ) (u i)

theorem typ_shift (κ : JSpace) (u : Pt ℤ) (s : κ.Ty) :
    κ.typ b ((κ.sites b).shift u s) = κ.typ b s := by
  cases κ with
  | joint =>
    cases s with
    | inl e =>
      change ((true, cellOffZ b (e.1 + coarseZ b u), some e.2) : Bool × Pt ℤ × Option Dir) =
        (true, cellOffZ b e.1, some e.2)
      rw [cellOffZ_shift]
    | inr e => rfl
  | fineL =>
    change ((true, cellOffZ b (s.1 + coarseZ b u), some s.2) : Bool × Pt ℤ × Option Dir) =
      (true, cellOffZ b s.1, some s.2)
    rw [cellOffZ_shift]
  | coarseL => rfl
  | fineP =>
    change ((true, cellOffZ b (s + coarseZ b u), none) : Bool × Pt ℤ × Option Dir) = (true, cellOffZ b s, none)
    rw [cellOffZ_shift]
  | coarseP => rfl

theorem len_shift (κ : JSpace) (u : Pt ℤ) (s : κ.Ty) : κ.len b ((κ.sites b).shift u s) = κ.len b s := by
  cases κ with
  | joint => cases s <;> rfl
  | _ => rfl

theorem dir_shift (κ : JSpace) (u : Pt ℤ) (s : κ.Ty) : κ.dir ((κ.sites b).shift u s) = κ.dir s := by
  cases κ with
  | joint => cases s <;> rfl
  | _ => rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}
variable {b : ℕ} {κ κ' : JSpace}

theorem lamC_shift (hb : 1 ≤ b) (φ : (Dir → ℝ) → ℝ)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (j : Fin 3) (u : Pt ℤ) (s : κ.Ty) (s' : κ'.Ty) :
    lamC φ b κ κ' Fl R j ((κ.sites b).shift u s) ((κ'.sites b).shift u s') = lamC φ b κ κ' Fl R j s s' := by
  simp only [lamC, len_shift, dir_shift, typ_shift, pos_shift κ hb, pos_shift κ' hb, add_sub_add_right_eq_sub]

theorem comm_leadC {X : Lie N} (hb : 1 ≤ b) (φ : (Dir → ℝ) → ℝ)
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} {R : ℝ}
    (hc : ∀ o j τ y, Commute (Matrix.of fun α β => Fl o R j τ α β y) (adMat X)) :
    (leadK X b κ κ' (lamC φ b κ κ' Fl R)).CommMagnetic X (κ.sites b) (κ'.sites b) ∧
      (leadK X b κ κ' (lamC φ b κ κ' Fl R)).CommColourX X :=
  ⟨commMagnetic_leadK hb _ (commute_lamC φ hc) (fun j u s s' => lamC_shift hb φ Fl R j u s s'),
    commColourX_leadK _ (commute_lamC φ hc)⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {b : ℕ}

theorem exists_coarse_of_cellOff {x x' : Pt ℤ} (h : cellOffZ b x = cellOffZ b x') :
    ∃ u : Pt ℤ, x = x' + coarseZ b u := by
  have hd : ∀ i, (b : ℤ) ∣ x i - x' i := by
    intro i
    have := congrFun h i
    simp only [cellOffZ] at this
    exact Int.ModEq.dvd this.symm
  refine ⟨fun i => (x i - x' i) / b, ?_⟩
  funext i
  simp only [coarseZ, Pi.add_apply]
  rw [Int.mul_ediv_cancel' (hd i)]
  ring

/-- **Two labels of one type differ by a coarse translation.** -/
theorem typ_eq (κ : JSpace) {s s₁ : κ.Ty} (h : κ.typ b s = κ.typ b s₁) :
    ∃ u : Pt ℤ, s = (κ.sites b).shift u s₁ := by
  cases κ with
  | joint =>
    cases s with
    | inl e =>
      cases s₁ with
      | inl e₁ =>
        change ((true, cellOffZ b e.1, some e.2) : Bool × Pt ℤ × Option Dir) = (true, cellOffZ b e₁.1, some e₁.2) at h
        simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
        obtain ⟨u, hu⟩ := exists_coarse_of_cellOff h.1
        exact ⟨u, by change Sum.inl e = Sum.inl (e₁.1 + coarseZ b u, e₁.2); rw [← hu, ← h.2]⟩
      | inr e₁ =>
        change ((true, cellOffZ b e.1, some e.2) : Bool × Pt ℤ × Option Dir) = (false, 0, some e₁.2) at h
        simp at h
    | inr e =>
      cases s₁ with
      | inl e₁ =>
        change ((false, 0, some e.2) : Bool × Pt ℤ × Option Dir) = (true, cellOffZ b e₁.1, some e₁.2) at h
        simp at h
      | inr e₁ =>
        change ((false, 0, some e.2) : Bool × Pt ℤ × Option Dir) = (false, 0, some e₁.2) at h
        simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
        exact ⟨e.1 - e₁.1, by change Sum.inr e = Sum.inr (e₁.1 + (e.1 - e₁.1), e₁.2); rw [← h]; simp⟩
  | fineL =>
    change ((true, cellOffZ b s.1, some s.2) : Bool × Pt ℤ × Option Dir) = (true, cellOffZ b s₁.1, some s₁.2) at h
    simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
    obtain ⟨u, hu⟩ := exists_coarse_of_cellOff h.1
    exact ⟨u, by change s = (s₁.1 + coarseZ b u, s₁.2); rw [← hu, ← h.2]⟩
  | coarseL =>
    change ((false, 0, some s.2) : Bool × Pt ℤ × Option Dir) = (false, 0, some s₁.2) at h
    simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
    exact ⟨s.1 - s₁.1, by change s = (s₁.1 + (s.1 - s₁.1), s₁.2); rw [← h]; simp⟩
  | fineP =>
    change ((true, fineType b s, none) : Bool × Pt ℤ × Option Dir) = (true, fineType b s₁, none) at h
    simp only [Prod.mk.injEq, true_and, and_true] at h
    obtain ⟨u, hu⟩ := exists_coarse_of_cellOff h
    exact ⟨u, hu⟩
  | coarseP =>
    exact ⟨s - s₁, by change s = s₁ + (s - s₁); abel⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ}

/-- Moving the first site to a representative of its type. -/
theorem fc_rep {X : Lie N} {b : ℕ} (hb : 1 ≤ b) {κ κ' : JSpace} {K : TKer N κ.Ty κ'.Ty}
    (hM : K.CommMagnetic X (κ.sites b) (κ'.sites b)) (hC : K.CommColourX X) {s s₀ : κ.Ty}
    (h : κ.typ b s = κ.typ b s₀) (s'' : κ'.Ty) :
    ∃ s₁ : κ'.Ty, κ'.typ b s₁ = κ'.typ b s'' ∧
      (κ.sites b).pos s₀ - (κ'.sites b).pos s₁ = (κ.sites b).pos s - (κ'.sites b).pos s'' ∧
      ∀ j : Fin 3, YMFlow.Lib.Taylor.fc X (κ.sites b) (κ'.sites b) K j s s'' = YMFlow.Lib.Taylor.fc X (κ.sites b) (κ'.sites b) K j s₀ s₁ := by
  obtain ⟨u, rfl⟩ := typ_eq κ h
  refine ⟨(κ'.sites b).shift (-u) s'', typ_shift κ' (-u) s'', ?_, fun j => ?_⟩
  · rw [pos_shift κ hb, pos_shift κ' hb, YMFlow.Lib.Misc.ptR_neg]; abel
  · rw [← fc_shift (pos_shift κ hb) (pos_shift κ' hb) hM hC u s₀ ((κ'.sites b).shift (-u) s'') j, shift_add,
      add_neg_cancel, shift_zero]

/-- **Assembly of the class.** -/
theorem isClassO_of_psi (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ' : JSpace) (a : ℤ) (K : ℝ → TKer N κ.Ty κ'.Ty)
    (hcomm : ∀ R : ℝ, 2 ≤ R → (K R).CommMagnetic X (κ.sites b) (κ'.sites b) ∧ (K R).CommColourX X)
    (Ψ : ℝ → Fin 3 → κ.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (P : ℕ → ℝ) (hP : ∀ q, 0 ≤ P q)
    (hΨ : ∀ R : ℝ, 2 ≤ R → ∀ j s r α β, ContDiff ℝ ∞ (Ψ R j s r α β) ∧ ∀ (q : ℕ) w,
      ‖iteratedFDeriv ℝ q (Ψ R j s r α β) w‖ ≤ P q * YMFlow.Lib.Series.Wt w ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * YMFlow.Lib.Series.LRw R w ^ C)
    (hrep : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s r s'' α β, κ'.typ b s'' = κ'.typ b r →
      YMFlow.Lib.Taylor.fc X (κ.sites b) (κ'.sites b) (K R) j s s'' α β = Ψ R j s r α β ((κ.sites b).pos s - (κ'.sites b).pos s'')) :
    IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a K := by
  classical
  set C' := max C (max (nearK (P 0) a C) 1)
  have hCC : C ≤ C' := le_max_left _ _
  have hC1 : 1 ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  set Fn : ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N →
      (Dir → ℝ) → ℝ := fun R j τ τ' α β =>
    if h : (∃ s, κ.typ b s = τ) ∧ ∃ s'', κ'.typ b s'' = τ' then Ψ R j h.1.choose h.2.choose α β else 0
  -- the values at all pairs of sites
  have hval : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s'' α β, YMFlow.Lib.Taylor.fc X (κ.sites b) (κ'.sites b) (K R) j s s'' α β =
      Fn R j (κ.typ b s) (κ'.typ b s'') α β ((κ.sites b).pos s - (κ'.sites b).pos s'') := by
    intro R hR j s s'' α β
    have hex : (∃ s₀, κ.typ b s₀ = κ.typ b s) ∧ ∃ s₁, κ'.typ b s₁ = κ'.typ b s'' := ⟨⟨s, rfl⟩, ⟨s'', rfl⟩⟩
    simp only [Fn, dif_pos hex]
    obtain ⟨s₁, h1, h2, h3⟩ := fc_rep hb (hcomm R hR).1 (hcomm R hR).2 hex.1.choose_spec.symm s''
    rw [h3 j, hrep R hR j _ _ s₁ α β (h1.trans hex.2.choose_spec.symm), h2]
  refine ⟨hcomm, C', fun q => P q * 2 ^ (|(a : ℝ) - 4 - q| + 4), Fn, fun R hR j => ⟨?_, ?_, ?_⟩⟩
  · -- near the origin
    intro s s'' α β hs
    have hlR := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R)
    have e := hval R hR j s s'' α β
    simp only [YMFlow.Lib.Taylor.fc, YMFlow.Lib.Taylor.tcM_Scaling] at e
    rw [e]
    set w := (κ.sites b).pos s - (κ'.sites b).pos s''
    have hw : ‖w‖ ≤ 1 := (YMFlow.Lib.Poly.norm_le_enorm4 w).trans hs
    by_cases hex : (∃ s₀, κ.typ b s₀ = κ.typ b s) ∧ ∃ s₁, κ'.typ b s₁ = κ'.typ b s''
    swap
    · simp only [Fn, dif_neg hex, Pi.zero_apply, abs_zero]
      exact mul_nonneg (zero_le_one.trans hC1) (Real.rpow_nonneg (zero_le_one.trans (YMFlow.Lib.Taylor.one_le_one_add_log hR)) _)
    simp only [Fn, dif_pos hex]
    have h0 := (hΨ R hR j hex.1.choose hex.2.choose α β).2 0 w
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h0
    refine h0.trans ?_
    have hW1 : YMFlow.Lib.Series.Wt w ^ ((a : ℝ) - 4 + 2 * (j : ℕ)) ≤ 2 ^ (|(a : ℝ) - 4| + 4) := by
      have hW2 : YMFlow.Lib.Series.Wt w ≤ 2 := by simp only [YMFlow.Lib.Series.Wt]; linarith
      refine (rpow_le_two_pow (YMFlow.Lib.Series.one_le_Wt w) hW2 _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have := two_rpow_abs_le a j 0
      have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (j : ℕ) ≤ 2)
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      calc |(a : ℝ) - 4 + 2 * (j : ℕ)| ≤ |(a : ℝ) - 4| + |2 * ((j : ℕ) : ℝ)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * ((j : ℕ) : ℝ) by positivity)]; linarith
    have hL1 : YMFlow.Lib.Series.LRw R w ^ C ≤ 2 ^ C * (1 + Real.log R) ^ C := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      refine Real.rpow_le_rpow (YMFlow.Lib.Series.LRw_pos hR w).le ?_ hC
      have := Real.log_le_sub_one_of_pos (by linarith [norm_nonneg w] : 0 < 2 + ‖w‖)
      simp only [YMFlow.Lib.Series.LRw]
      linarith
    have hn : nearK (P 0) a C ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
    have hP1 := YMFlow.Lib.Taylor.one_le_one_add_log hR
    have hLC := Real.rpow_pos_of_pos (YMFlow.Lib.Series.LRw_pos hR w) C
    calc P 0 * YMFlow.Lib.Series.Wt w ^ ((a : ℝ) - 4 + 2 * (j : ℕ)) * YMFlow.Lib.Series.LRw R w ^ C
        ≤ P 0 * 2 ^ (|(a : ℝ) - 4| + 4) * (2 ^ C * (1 + Real.log R) ^ C) := by
          have := hP 0
          gcongr
      _ = nearK (P 0) a C * (1 + Real.log R) ^ C := by simp only [nearK]; ring
      _ ≤ C' * (1 + Real.log R) ^ C' := mul_le_mul hn (Real.rpow_le_rpow_of_exponent_le hP1 hCC)
          (Real.rpow_nonneg (by linarith) _) (by linarith)
  · intro s s'' α β _
    exact hval R hR j s s'' α β
  · intro τ τ' α β
    by_cases hex : (∃ s, κ.typ b s = τ) ∧ ∃ s'', κ'.typ b s'' = τ'
    swap
    · simp only [Fn, dif_neg hex]
      refine ⟨contDiff_const, fun q x hx => ?_⟩
      rw [iteratedFDeriv_eventually_zero (f := (0 : (Dir → ℝ) → ℝ)) Filter.EventuallyEq.rfl q, norm_zero]
      have := hP q
      have := one_le_logw hR x
      have := Real.rpow_pos_of_pos (by linarith : 0 < enorm4 x) ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log R + Real.log (2 + enorm4 x)) C'
      positivity
    simp only [Fn, dif_pos hex]
    refine ⟨(hΨ R hR j _ _ α β).1, fun q x hx => ((hΨ R hR j _ _ α β).2 q x).trans ?_⟩
    have h1 := Wt_rpow_le_enorm4 hx ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
    have h2 := two_rpow_abs_le a j q
    have hL := one_le_logw hR x
    have h3 : YMFlow.Lib.Series.LRw R x ^ C ≤ (Real.log R + Real.log (2 + enorm4 x)) ^ C' :=
      (Real.rpow_le_rpow (YMFlow.Lib.Series.LRw_pos hR x).le (LRw_le_logw R x) hC).trans
        (Real.rpow_le_rpow_of_exponent_le hL hCC)
    have hE := Real.rpow_pos_of_pos (by linarith : 0 < enorm4 x) ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
    have := hP q
    have := Real.rpow_pos_of_pos (YMFlow.Lib.Series.LRw_pos hR x) C
    calc P q * YMFlow.Lib.Series.Wt x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * YMFlow.Lib.Series.LRw R x ^ C
        ≤ P q * (2 ^ |(a : ℝ) - 4 + 2 * (j : ℕ) - q| * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q)) *
          (Real.log R + Real.log (2 + enorm4 x)) ^ C' := by
          gcongr
      _ ≤ P q * (2 ^ (|(a : ℝ) - 4 - q| + 4) * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q)) *
          (Real.log R + Real.log (2 + enorm4 x)) ^ C' := by
          gcongr
      _ = _ := by ring

/-- **The extension takes the values of `F̂_j` at the lattice points.** -/
theorem ext_lattice (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ₀ κ' : JSpace) (F : TKer N κ₀.Ty κ'.Ty) (j : ℕ)
    (fn : (Dir → ℝ) → ℝ) (s' : κ₀.Ty) {r s'' : κ'.Ty} (h : κ'.typ b s'' = κ'.typ b r) (γ β : LieIdx N) :
    ext X b κ₀ κ' F j fn s' r γ β ((κ₀.sites b).pos s' - (κ'.sites b).pos s'') =
      YMFlow.Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F j s' s'' γ β := by
  obtain ⟨k, rfl⟩ := typ_eq κ' h
  simp only [ext]
  rw [pos_sub_shift κ₀ κ' hb, dsum_lattice]
  ring

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {b : ℕ}

/-- The length as a function of the type. -/
def tlen (b : ℕ) (τ : Bool × Pt ℤ × Option Dir) : ℝ :=
  match τ.2.2 with
  | none => 1
  | some _ => if τ.1 then (b : ℝ)⁻¹ else 1

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}

theorem abs_tlen_le {b : ℕ} (hb : 1 ≤ b) (τ : Bool × Pt ℤ × Option Dir) : |tlen b τ| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have h1 : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hb)
  unfold tlen
  split
  · simp
  · split_ifs <;> simp [abs_of_nonneg h0, h1]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {b : ℕ}

theorem len_typ (κ : JSpace) (s : κ.Ty) : κ.len b s = tlen b (κ.typ b s) := by
  cases κ with
  | joint => cases s <;> rfl
  | _ => rfl

theorem dir_typ (κ : JSpace) (s : κ.Ty) : κ.dir s = (κ.typ b s).2.2 := by
  cases κ with
  | joint => cases s <;> rfl
  | _ => rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}

/-- **A lead cut off by `ψ` is in every class.** -/
theorem isClassO_short {X : Lie N} {b : ℕ} (hb : 1 ≤ b) {κ κ' : JSpace} {a : ℤ}
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hFl : YMFlow.M3.Compositions.IsLeadFun X a Fl) (a' : ℤ) :
    IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a'
      (fun R => leadK X b κ κ' (lamC (fun v => psiB v) b κ κ' Fl R)) := by
  obtain ⟨C, Cq, hC1, hCq, hF⟩ := leadData hFl
  choose B hB using fun m => YMFlow.Lib.Taylor.deriv_bound_of_compact contDiff_psi psiB.hasCompactSupport m
  have hB' : ∀ i v, ‖iteratedFDeriv ℝ i (fun w => psiB w) v‖ ≤ max (B i) 0 := fun i v =>
    (hB i v).trans (le_max_left _ _)
  refine isClassO_of_fc a' _ (fun R hR => comm_leadC hb _ fun o j τ y => (hF o R j τ hR).1 y)
    (fun R j τ τ' α β v => tlen b τ * (psiB v * Fl τ.2.2 R j τ' α β v)) C
    (fun j => psiK (fun i => max (B i) 0) Cq ((a : ℝ) - 4 + 2 * (j : ℕ)) ((a' : ℝ) - 4 + 2 * (j : ℕ)))
    (fun j q => ?_) (fun R hR j s s' α β => ?_) (fun R hR j τ τ' α β => ⟨?_, fun v hv => ?_, ?_⟩)
  · simp only [psiK]
    refine mul_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    have := hCq (q - i)
    positivity
  · rw [fc_leadK]
    simp only [lamC, Matrix.of_apply, len_typ, dir_typ (b := b) κ s]
  · exact contDiff_const.mul (contDiff_psi.mul ((hF _ R j τ' hR).2 α β).1)
  · have h1 := abs_tlen_le hb τ
    have h2 := abs_psi_le v
    have h3 := ((hF τ.2.2 R j τ' hR).2 α β).2.1 v hv
    rw [abs_mul, abs_mul]
    have h4 : 0 ≤ C * (1 + Real.log R) ^ C := by
      have := YMFlow.Lib.Taylor.one_le_one_add_log hR; positivity
    calc |tlen b τ| * (|psiB v| * |Fl τ.2.2 R j τ' α β v|) ≤ 1 * (1 * (C * (1 + Real.log R) ^ C)) := by
          gcongr
      _ = _ := by ring
  · have hFl' := (hF τ.2.2 R j τ' hR).2 α β
    exact ebound_const_mul (contDiff_psi.mul hFl'.1)
      (ebound_psi_mul hR hCq hFl'.1 hFl'.2.2 (fun i => le_max_right _ _) hB') (abs_tlen_le hb τ)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {b : ℕ}

theorem len_nonneg (κ : JSpace) (s : κ.Ty) : 0 ≤ κ.len b s := by
  cases κ with
  | joint => cases s <;> simp [JSpace.len, jlen]
  | _ => simp [JSpace.len]

theorem len_le_one (κ : JSpace) (hb : 1 ≤ b) (s : κ.Ty) : κ.len b s ≤ 1 := by
  have : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hb)
  cases κ with
  | joint => cases s <;> simp [JSpace.len, jlen, this]
  | _ => simp [JSpace.len, this]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow

/-- The hypotheses on the derivatives of a smooth function. -/
def DBound (e C R : ℝ) (Kp : ℕ → ℝ) (g : (Dir → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ (p : ℕ) (v : Dir → ℝ), ‖iteratedFDeriv ℝ p g v‖ ≤ Kp p * YMFlow.Lib.Series.Wt v ^ (e - p) * YMFlow.Lib.Series.LRw R v ^ C

end YMFlow.Lib.Resolvent
