module

public import SigmaModel.Proofs.Mass.TestScore.Energy
public import SigmaModel.Proofs.Mass.TestScore.Pairing

/-! MassTestScoreBound, L6302–L6305 and L6318. -/

public section

open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel.MassTestScore

open Bg FormCalc

variable {n R : ℕ} [NeZero R]

private theorem rotation_inner (X : Finset (Site R R)) (f : Site R R → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : Config (Site R R) n) (v : Arr ℝ (Site R R) n 1) :
    ⟪arr (rotArr (fun x => if x ∈ X then f x else 0) (fun _ => A) q), v⟫_ℝ =
      ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i * v (fun _ => (x.val,i)) := by
  classical
  rw [PiLp.inner_apply]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Site R R × Fin n)) _
    (fun z => (if z.1 ∈ X then f z.1 else 0) * (rotField A q z.1) z.2 *
      v (fun _ => (z.1,z.2))) (by
      intro I
      have hi : (fun _ : Fin 1 => I 0) = I := funext fun k =>
        congrArg I (Subsingleton.elim 0 k)
      simp [arr, rotArr, rotField, oneArr, RCLike.inner_apply, Equiv.funUnique,
        Equiv.piUnique, hi, mul_comm]
      split <;> simp [* , mul_comm])]
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [show (Finset.univ.filter fun x : Site R R => x ∈ X) = X by ext x; simp]
  exact (Finset.sum_attach X _).symm

/-- A bounded measurable rotation multiplier defines a continuous pairing on L². -/
theorem weighted_rotation_pairing (X : Finset (Site R R)) (f : Site R R → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ]
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₀ : ∀ q, |χ q| ≤ 1) :
    ∃ T : Lp (Arr ℝ (Site R R) n 1) 2 μ, ∀ D : FormSp ℝ μ 1,
      let I := fun q => χ q * ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i *
        D.val q (fun _ => (x.val,i))
      Integrable I μ ∧ (∫ q, I q ∂μ) = ⟪T,D.val⟫_ℝ := by
  classical
  let W (q : Config (Site R R) n) := arr
    (rotArr (fun x => if x ∈ X then f x else 0) (fun _ => A) q)
  have hW : Continuous W := ScreenHoleLabelEnergy.continuous_arr
    (ScreenHoleLabelEnergy.continuous_rot A _)
  obtain ⟨B, hB⟩ := (isCompact_range hW).isBounded.exists_norm_le
  let H (q : Config (Site R R) n) := χ q • W q
  have hH : MemLp H 2 μ := MemLp.of_bound
    (hχ.smul hW.measurable).aestronglyMeasurable B (.of_forall fun q => by
      change ‖χ q • W q‖ ≤ B
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₀ q)).trans (hB _ ⟨q,rfl⟩))
  refine ⟨hH.toLp H, fun D => ?_⟩
  let I := fun q => χ q * ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i *
    D.val q (fun _ => (x.val,i))
  have he : (fun q => ⟪(hH.toLp H) q, D.val q⟫_ℝ) =ᵐ[μ] I := by
    filter_upwards [hH.coeFn_toLp] with q hq
    rw [hq]
    change ⟪χ q • W q, D.val q⟫_ℝ = _
    rw [real_inner_smul_left, rotation_inner]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he,
    (integral_congr_ae he.symm).trans (L2.inner_def _ _).symm⟩

/-- The weighted conditional score estimate extends from smooth trials to the closed graph. -/
theorem weighted_graph_bound (hn : 0 < n) (β c : ℝ) (hc : 0 < c)
    (X : Finset (Site R R)) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : Site R R → ℝ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₀ : ∀ q, |χ q| ≤ 1)
    (hχX : DependsOn χ (↑X : Set (Site R R))ᶜ)
    (E : Config (Site R R) n → ℝ)
    (hE : ∀ η, E η = minCost (fun _ : X => c)
      (funCls (condLaw β X η) fun q => screenBoxScore β X A f (glue X q η)))
    (hEi : Integrable E μ)
    (V : extGraph ℝ μ (fun _ => 1) 0) :
    let I := fun q => χ q * ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i *
      V.val.snd.val q (fun _ => (x.val,i))
    Integrable I μ ∧ |∫ q, I q ∂μ| ≤ √(∫ η, E η ∂μ) * (‖V.val.fst‖ + c * ‖V.val.snd‖) := by
  classical
  intro I
  obtain ⟨T, hT⟩ := weighted_rotation_pairing X f A μ χ hχ hχ₀
  refine ⟨(hT V.val.snd).1, ?_⟩
  rw [(hT V.val.snd).2]
  let S : Set (WithLp 2 (FormSp ℝ μ 0 × FormSp ℝ μ 1)) := {P |
    |⟪T,P.snd.val⟫_ℝ| ≤ √(∫ η, E η ∂μ) * (‖P.fst‖ + c*‖P.snd‖)}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hcore : Set.range (FormLinks.smoothGraphPair μ (p := 0)) ⊆ S := by
    rintro _ ⟨a,rfl⟩
    let P := FormLinks.smoothGraphPair μ a
    have h := weighted_smooth_bound hn β c hc X A hA f μ hμ χ hχ hχ₀ hχX E hE hEi a
    have ha := (FormLinks.smoothGraphPair_class (ν := μ) a).2
    have he : (fun q => χ q * ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i *
        P.snd.val q (fun _ => (x.val,i))) =ᵐ[μ]
        (fun q => χ q * ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i *
        a.ext (fun _ => 1) q (fun _ => (x.val,i))) := by
      filter_upwards [ha] with q hq
      change P.snd.val q = arr (a.ext (fun _ => 1) q) at hq
      rw [hq]
      simp [arr]
    have hh := (hT P.snd).2
    rw [integral_congr_ae he] at hh
    change |⟪T,P.snd.val⟫_ℝ| ≤ √(∫ η, E η ∂μ) * (‖P.fst‖ + c*‖P.snd‖)
    rw [← hh]
    have hp := FormLinks.smoothGraphPair_class (ν := μ) a
    have hcls := (SmoothFormClass.proof ℝ (Site R R) n 0 a (fun _ => 1)).2.2 μ
    have h0 : P.fst = cls μ a.val := Subtype.ext (Lp.ext (hp.1.trans hcls.1.symm))
    have h1 : P.snd = cls μ (a.ext (fun _ => 1)) :=
      Subtype.ext (Lp.ext (hp.2.trans hcls.2.1.symm))
    rw [h0,h1]
    exact h
  have hv : V.val ∈ closure (Set.range (FormLinks.smoothGraphPair μ (p := 0))) := by
    rw [← FormLinks.extGraph_eq_closure]
    exact V.property
  exact closure_minimal hcore hS hv

end SigmaModel.MassTestScore

namespace SigmaModel

open Bg FormCalc MassTestScore ScreenHoleLabelEnergy

/-- The first rotation test estimate of L6304–L6305. -/
theorem MassTestScoreBound.proof : MassTestScoreBound.Stmt := by
  intro n L hn hL K hK
  obtain ⟨C,hC,henergy⟩ := MassTestScoreEnergy.proof n L hn hL K hK
  refine ⟨√C, Real.sqrt_pos.mpr hC, ?_⟩
  intro β B j k R _ hβ hb hk h64 hR ht o a ha μ X χ hχ hχ₀ hχX V I
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let ell := L^j
  let M := L^k*ell
  let A := planeGen a.1 a.2
  let f := massRotationProfile o ell M
  let c := (ell : ℝ)/√β
  have he : 0 < ell := Nat.pow_pos (by omega : 0 < L)
  have hc : 0 < c := by dsimp [c]; positivity
  let E (η : Config (Site R R) n) :=
    let ν := condLaw β X η
    let S := funCls (𝕜 := ℝ) ν fun q => screenBoxScore β X A f (glue X q η)
    ⟪S, (minPair (extGraph ℝ ν (fun _ => c) 0) S).fst⟫_ℝ
  have hE (η : Config (Site R R) n) : E η = minCost (fun _ : X => c)
      (funCls (condLaw β X η) fun q => screenBoxScore β X A f (glue X q η)) := by
    unfold E minCost
    exact (FormCalc.Response.minPair_norm _ _).symm
  obtain ⟨hEi,hEb⟩ := henergy β B j k R hβ (by linarith) hk h64 hR ht o a ha
  have hμ := (TorusDisintegration.proof n (by omega) β R R).2 X
  have h := weighted_graph_bound (by omega) β c hc X A (plane_skew a) f μ hμ χ hχ hχ₀
    hχX E hE hEi V
  have hI : I = fun q => χ q * ∑ x : X, f x * ∑ i : Fin n, (rotField A q x.val) i *
      V.val.snd.val q (fun _ => (x.val,i)) := by
    funext q
    unfold I massRotationAction
    congr 1
    exact (Finset.sum_attach X (fun x => f x * ∑ i : Fin n, (rotField A q x) i *
      V.val.snd.val q (fun _ => (x,i)))).symm
  rw [hI]
  refine ⟨h.1, h.2.trans ?_⟩
  have hN : 0 ≤ ‖V.val.fst‖ + c*‖V.val.snd‖ := by positivity
  have hh := Real.sqrt_le_sqrt hEb
  change √(∫ η, E η ∂μ) ≤ √(C * (B j / k)) at hh
  rw [Real.sqrt_mul hC.le] at hh
  have hc' : c = (L : ℝ)^j/√β := by dsimp [c,ell]; push_cast; rfl
  simpa only [hc'] using mul_le_mul_of_nonneg_right hh hN

end SigmaModel
