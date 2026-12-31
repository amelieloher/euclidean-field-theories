module
public import SigmaModel.Proofs.Screen.Decrease.BoxCutoff
public import SigmaModel.Proofs.Screen.Decrease.Sources
public import SigmaModel.Proofs.Screen.Wave.FormCompression

/-! Conditional commutator adjunction, L6029–L6032, with the two parts of the score.
The scalar class identity is adapted from sigma-model, `Proofs/Cost/FixedRotation/Norm.lean`. -/

public section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenWaveProof ScreenInterior

variable {n t w : ℕ}

theorem expLaw_add_const {ι : Type} [Fintype ι] (U : (ι → Amb n) → ℝ) (k : ℝ) :
    expLaw (fun u => U u + k) = ENNReal.ofReal (Real.exp (-k)) • expLaw U := by
  unfold expLaw
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext q
  change ENNReal.ofReal (Real.exp (-(U (ambient q) + k))) =
    ENNReal.ofReal (Real.exp (-k)) * ENNReal.ofReal (Real.exp (-U (ambient q)))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

theorem commForm_continuous {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (I : Idx ι n 2) :
    Continuous (fun q => screenCommForm f A q I) := by
  unfold screenCommForm
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro y _
  apply continuous_finsetSum
  intro b _
  apply continuous_finsetSum
  intro d _
  exact continuous_const.mul (ScreenCommutators.rotationWedge_continuous _ _ _ _ _)

/-- The raw fields in the bracket are continuous on the product of spheres. -/
theorem commScore_continuous {ι : Type} [Fintype ι] (β : ℝ) (c : ι → ι → ℝ)
    (g : ι → Amb n) (f : ι → ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (I : Idx ι n 1) :
    Continuous fun q => oneArr (fun x i =>
      (a • rotField A q x + screenCommScore β c g f A q x) i) I := by
  have hr := ScreenCommutators.rotField_continuous (ι := ι) A (I 0).1
  have hs (b : Fin n × Fin n) :
      Continuous fun q : Config ι n =>
        rotScore (𝕜 := ℝ) β c g (fun x => f x (I 0).1) (planeGen b.1 b.2) (ambient q) :=
    (ScreenCommutators.rotScore_continuous _ _ _ _ _).comp Codifferential.continuous_ambient
  unfold oneArr screenCommScore
  apply (PiLp.continuous_apply 2 _ _).comp
  exact ((continuous_const : Continuous (fun _ : Config ι n => a)).smul hr).add
    (continuous_finsetSum _ fun b _ =>
      (hs b).smul (ScreenCommutators.rotField_continuous _ _))

private theorem cls_smul {ι : Type} [Fintype ι] {d : ℕ} {μ : Measure (Config ι n)}
    (c : ℝ) (W : Config ι n → Idx ι n d → ℝ)
    (hW : MemLp (fun q => arr (W q)) 2 μ) :
    cls μ (c • W) = c • cls μ W := by
  have he : (fun q => arr ((c • W) q)) = c • (fun q => arr (W q)) := by
    funext q
    apply PiLp.ext
    intro I
    simp [arr, mul_left_comm]
  have hm : MemLp (fun q => arr ((c • W) q)) 2 μ := he ▸ hW.const_smul c
  simp only [cls, dite_eq_left hm, dite_eq_left hW, ← map_smul]
  congr 1
  exact Lp.ext (by
    filter_upwards [hm.coeFn_toLp, hW.coeFn_toLp, Lp.coeFn_smul c (hW.toLp _)] with q h₁ h₂ h₃
    rw [h₁, h₃]
    change arr ((c • W) q) = c • ((hW.toLp _) q)
    rw [h₂]
    exact congrFun he q)

/-- The normalized real adjunction, with the split score. -/
theorem box_bracket (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β)
    (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n)
    (hA : A ∈ planes n) (hdiag : ∀ x, f x x = 1) (hsymm : ∀ x y, f x y = f y x)
    (P : Set (Site t w)) (η : Config (Site t w) n) :
    let ν := condLaw β X η
    let U := boxArr X (rotArr (𝕜 := ℝ) (fun _ => 1) fun _ => planeGen A.1 A.2) η
    let T := screenCommForm (fun x y : X => f x y) (planeGen A.1 A.2)
    let W := boxArr X (commOneSource β X f A P) η
    let O := boxArr X (commOneSource β X f A Pᶜ) η
    GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) (cls ν T)
      (((n : ℝ)-2) • cls ν U + cls ν W + cls ν O) := by
  classical
  intro ν U T W O
  let c := bondCount (Subtype.val : X → Site t w)
  let g := exteriorField X η
  let F := fun x y : X => f x y
  let R := planeGen A.1 A.2
  let a := (n : ℝ)-2
  let L := fun q : Config X n => oneArr fun x i =>
    (a • rotField R q x + screenCommScore β c g F R q x) i
  have hT (I : Idx X n 2) : Continuous fun q => T q I := commForm_continuous F R I
  have hL (I : Idx X n 1) : Continuous fun q => L q I :=
    commScore_continuous β c g F R a I
  have H := ScreenBracket.proof X n β c g F A hn hβ boxBond_symm
    (fun x => hdiag x) (fun x y => hsymm x y) hA
  let ν₀ := expLaw (pairPotential β c g)
  let := Codifferential.finite_expLaw (pair_smooth β c g).continuous
  have hadj : GraphAdjoint (extGraph ℝ ν₀ (fun _ => 1) 1) (cls ν₀ T) (cls ν₀ L) := H
  obtain ⟨k,hk⟩ := box_law (by omega : 0 < n) β X η
  have hν : ν = ENNReal.ofReal (Real.exp (-k)) • ν₀ := hk.trans (expLaw_add_const _ _)
  have hadj' : GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) (cls ν T) (cls ν L) := by
    rw [hν]
    exact adjoint_smul_law _ ENNReal.ofReal_ne_top _ _ _
      (continuous_array_memLp T hT) (continuous_array_memLp L hL) hadj
  have hUeq (q : Config X n) (I : Idx X n 1) :
      U q I = rotField R q (I 0).1 (I 0).2 := by
    simp only [U, boxArr, rotArr, oneArr, R, rotField, glue_of_mem q η (I 0).1.property,
      one_mul, RCLike.ofReal_real_eq_id, id_eq]
  have he (q : Config X n) (I : Idx X n 1) :
      L q I = a * U q I + W q I + O q I := by
    dsimp only [L,W,O]
    rw [commOneSource_box, commOneSource_box, hUeq]
    change (a • rotField R q (I 0).1 + screenCommScore β c g F R q (I 0).1) (I 0).2 = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases h : (I 0).1.val ∈ P <;> simp [h, R, F, c, g]
  let := isProbabilityMeasure_condLaw (by omega : 0 < n) β X η
  have hU (I : Idx X n 1) : Continuous fun q => U q I := by
    simp_rw [hUeq]
    exact (PiLp.continuous_apply 2 _ _).comp
      (ScreenCommutators.rotField_continuous R (I 0).1)
  have hW (I : Idx X n 1) : Continuous fun q => W q I :=
    (commOneSource_continuous β X f A P _).comp (continuous_glue X η)
  have hO (I : Idx X n 1) : Continuous fun q => O q I :=
    (commOneSource_continuous β X f A Pᶜ _).comp (continuous_glue X η)
  have hEq : cls ν L = a • cls ν U + cls ν W + cls ν O := by
    let U' := a • U
    let UW := fun q => U' q + W q
    have hU' : MemLp (fun q => arr (U' q)) 2 ν :=
      continuous_array_memLp U' (fun I => continuous_const.mul (hU I))
    have hUW : MemLp (fun q => arr (UW q)) 2 ν :=
      continuous_array_memLp UW (fun I => (continuous_const.mul (hU I)).add (hW I))
    rw [show L = fun q => UW q + O q from funext fun q => funext fun I => he q I,
      CostTraceLow.cls_add hUW (continuous_array_memLp O hO)]
    have hUw : cls ν UW = cls ν U' + cls ν W :=
      CostTraceLow.cls_add hU' (continuous_array_memLp W hW)
    rw [hUw, show cls ν U' = a • cls ν U from cls_smul a U (continuous_array_memLp U hU)]
  rw [hEq] at hadj'
  exact hadj'

end SigmaModel.ScreenDecrease
