module

public import SigmaModel.Proofs.Stiff.Convexity.Regular
public import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Smoothness and jets of the regular potential

P2:L2528–2536. The potential has temperate growth and the derivatives of its remainder
which `ConditionalTaylor` bounds are the derivatives of the outer function of the cutoff.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Filter Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology Matrix

/-- A function of temperate growth has polynomial jets. -/
theorem polynomialJets_of_temperate {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : Function.HasTemperateGrowth f) : Bg.HasPolynomialJets f := by
  refine ⟨hf.1, fun r => ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 r
  refine ⟨max C 0, k, le_max_right _ _, fun z => (h z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

variable {g : Grid} {d : ℕ}

namespace Setup

variable (S : Setup g d)

theorem outer_contDiffAt (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) S.outer (S.base, S.cutMap z) := by
  obtain ⟨q, hq, hchart, hmean⟩ := S.domain z
  set r₀ := (S.base, S.cutMap z) with hr₀
  have hspin : S.spinMap r₀ = fun x => (q x : Amb (d+1)) := by
    funext x
    rw [hr₀, spinMap_base, hq]
    rfl
  have hu : ∀ x, ‖r₀.2 x‖ < 1 := fun x =>
    (S.norm_cutMap z x).trans_lt (by linarith [S.tau_lt, S.tau_pos])
  have hw : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => r.2 x) r₀ :=
    fun x => ((contDiff_apply ℝ (Amb d) x).comp contDiff_snd).contDiffAt
  have hsq : ∀ x, 1 - ‖r₀.2 x‖ ^ 2 ≠ 0 := fun x => by
    have h1 := hu x
    have h0 := norm_nonneg (r₀.2 x)
    have : ‖r₀.2 x‖ ^ 2 < 1 := by nlinarith
    linarith
  have hP : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => S.predAt r.1 x) r₀ := fun x =>
    ContDiffAt.comp (f := Prod.fst) (g := fun p => S.predAt p x) r₀
      (S.predAt_contDiffAt x) contDiffAt_fst
  have hF : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => S.frameAt r.1 x (r.2 x)) r₀ := by
    intro x
    have hv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => S.e x (r.2 x)) r₀ :=
      (S.e x).toContinuousLinearMap.contDiff.contDiffAt.comp r₀ (hw x)
    have hne : (1 : ℝ) + inner ℝ (S.D.pred S.V x) (S.predAt r₀.1 x) ≠ 0 := by
      rw [show r₀.1 = S.base from rfl, predAt_base, real_inner_self_eq_norm_sq, norm_pred]
      norm_num
    unfold frameAt transport
    exact hv.sub ((((hP x).inner ℝ hv).div
      (contDiffAt_const.add (contDiffAt_const.inner ℝ (hP x))) hne).smul
      (contDiffAt_const.add (hP x)))
  have hs : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => S.spinMap r x) r₀ := by
    intro x
    exact ((contDiffAt_const.sub ((hw x).norm_sq ℝ)).sqrt (hsq x)).smul (hP x) |>.add (hF x)
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) S.spinMap r₀ := contDiffAt_pi.mpr hs
  have hU : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension S.D.incoming.U) (S.spinMap r₀) := by
    refine S.smoothU.contDiffAt
      ((CompactLocalCentres.isOpen_ambientChart _
        (CompactMinimumTools.isOpen_chart _)).mem_nhds ?_)
    rw [hspin]
    refine ⟨fun x => ne_zero_of_mem_unit_sphere (q x), ?_⟩
    simp only [CompactLocalCentres.unitSpin_coe]
    exact hchart
  have hne : ∀ x, S.spinMap r₀ x ≠ 0 := fun x => by
    rw [hspin]
    exact ne_zero_of_mem_unit_sphere (q x)
  have hH : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => hat (S.spinMap r x)) r₀ := fun x =>
    ContDiffAt.comp (g := hat) (f := fun r => S.spinMap r x) r₀
      (CompactMinimumTools.hat_contDiffAt (hne x)) (hs x)
  have hY : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => hat (r.1 Y)) r₀ := by
    intro Y
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => r.1 Y) r₀ :=
      ((contDiff_apply ℝ (Amb (d+1)) Y).comp contDiff_fst).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) hat (r₀.1 Y) :=
      CompactMinimumTools.hat_contDiffAt (ne_zero_of_mem_unit_sphere (S.V Y))
    exact ContDiffAt.comp (f := fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => r.1 Y) r₀ h2 h1
  have hM : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞) (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) =>
      hat (∑ x, g.Q S.D.φ Y x • hat (S.spinMap r x))) r₀ := by
    intro Y
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) =>
        ∑ x, g.Q S.D.φ Y x • hat (S.spinMap r x)) r₀ :=
      ContDiffAt.sum fun x _ => (hH x).const_smul _
    have h2 : (∑ x, g.Q S.D.φ Y x • hat (S.spinMap r₀ x)) = g.mean S.D.φ q Y := by
      unfold Grid.mean
      simp only [hspin, CompactMinimumTools.hat_coe]
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) hat
        (∑ x, g.Q S.D.φ Y x • hat (S.spinMap r₀ x)) := by
      rw [h2]
      exact CompactMinimumTools.hat_contDiffAt (hmean Y)
    exact ContDiffAt.comp (g := hat)
      (f := fun r => ∑ x, g.Q S.D.φ Y x • hat (S.spinMap r x)) r₀ h3 h1
  unfold outer
  refine ContDiffAt.add (ContDiffAt.sub (ContDiffAt.add ?_ ?_) ?_) ?_
  · exact hU.comp r₀ hsm
  · exact ContDiffAt.sum fun Y _ => (((hY Y).sub (hM Y)).norm_sq ℝ).div_const _
  · refine (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_).div_const _
    exact contDiffAt_const.mul ((hF x).inner ℝ (hF y))
  · refine (ContDiffAt.sum fun x _ => ?_).div_const _
    exact (contDiffAt_const.sub ((hw x).norm_sq ℝ)).log (hsq x)

theorem cutMap_contDiff : ContDiff ℝ (⊤ : ℕ∞) S.cutMap :=
  contDiff_pi.mpr fun x => (cut_contDiff _ S.tau_pos).comp (siteL x).contDiff

theorem isCompact_range_cutMap : IsCompact (range S.cutMap) := by
  have h : range S.cutMap = Set.univ.pi fun _ : g.X =>
      cutCoord S.D.trunc S.D.tests.τ '' Metric.closedBall (0 : Amb d) (S.D.tests.τ/16) := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩ x _
      by_cases hz : ‖siteL x z‖ ≤ S.D.tests.τ/16
      · exact ⟨siteL x z, by simpa using hz, rfl⟩
      · refine ⟨0, Metric.mem_closedBall_self (by have := S.tau_pos; positivity), ?_⟩
        change _ = cutCoord S.D.trunc S.D.tests.τ (siteL x z)
        rw [cut_eq_zero _ S.tau_pos (not_le.mp hz).le, cutCoord, smul_zero]
    · intro hw
      choose ζ _ hζ using fun x => hw x (mem_univ x)
      refine ⟨∑ x, insL x (ζ x), funext fun x => ?_⟩
      have : siteL x (∑ y, insL y (ζ y)) = ζ x := by
        simp only [map_sum, siteL_insL, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [cutMap, this, hζ]
  rw [h]
  exact isCompact_univ_pi fun _ =>
    (isCompact_closedBall _ _).image (cut_contDiff _ S.tau_pos).continuous

theorem cutMap_jets (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, LiftFlatScore.JetAt r S.cutMap z C := by
  have hc := cut_contDiff (d := d) S.D.trunc S.tau_pos
  have hj : ∀ j : ℕ, ∃ C : ℝ, ∀ w : Amb d,
      ‖iteratedFDeriv ℝ j (cutCoord S.D.trunc S.D.tests.τ) w‖ ≤ C := fun j =>
    ((cut_compact S.D.trunc S.tau_pos).iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (hc.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top))
  choose C hC using hj
  have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
  set B := ∑ j ∈ Finset.range (r+1), C j * ∑ x : g.X, ‖(siteL x : EuclidCoords g.X d →L[ℝ] _)‖ ^ j
    with hB
  have hterm : ∀ j, 0 ≤ C j * ∑ x : g.X, ‖(siteL x : EuclidCoords g.X d →L[ℝ] _)‖ ^ j :=
    fun j => mul_nonneg (hC0 j) (Finset.sum_nonneg fun _ _ => by positivity)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hterm j
  refine ⟨B, hB0, fun z => SpinAuxPotential.jet_pi hB0 fun x => ?_⟩
  have h : ContDiff ℝ r (cutCoord S.D.trunc S.D.tests.τ : Amb d → Amb d) :=
    hc.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨(h.comp (siteL x).contDiff).contDiffAt, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (cutCoord S.D.trunc S.D.tests.τ ∘ siteL x) z‖ ≤ B
  rw [(siteL x).iteratedFDeriv_comp_right h z hj']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => hterm j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  exact mul_le_mul (hC j _) (Finset.single_le_sum
    (f := fun x : g.X => ‖(siteL x : EuclidCoords g.X d →L[ℝ] _)‖ ^ j)
    (fun _ _ => by positivity) (Finset.mem_univ x)) (by positivity) (hC0 j)

/-- A function smooth on the range of the cutoff has polynomial jets after it. -/
theorem polynomialJets_cut {f : (g.X → Amb d) → ℝ}
    (hf : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) f (S.cutMap z)) :
    Bg.HasPolynomialJets (f ∘ S.cutMap) := by
  refine LiftUncut.polynomialJets_compact S.isCompact_range_cutMap (fun z => mem_range_self z)
    S.cutMap_jets ?_
  rintro y ⟨z, rfl⟩
  exact hf z

/-- The potential without the form. -/
@[expose] noncomputable def rest (z : EuclidCoords g.X d) : ℝ := S.outer (S.base, S.cutMap z)

theorem rest_jets : Bg.HasPolynomialJets S.rest := by
  refine S.polynomialJets_cut (f := fun u => S.outer (S.base, u)) fun z => ?_
  exact (S.outer_contDiffAt z).comp (S.cutMap z) (contDiffAt_const.prodMk contDiffAt_id)

/-- The precision form in site coordinates. -/
@[expose] noncomputable def aform :
    EuclidCoords g.X d →L[ℝ] EuclidCoords g.X d →L[ℝ] ℝ :=
  ∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y •
    (innerSL ℝ : Amb (d+1) →L[ℝ] Amb (d+1) →L[ℝ] ℝ).bilinearComp
      ((S.e x).toContinuousLinearMap.comp (siteL x))
      ((S.e y).toContinuousLinearMap.comp (siteL y))

theorem aform_apply (h k : EuclidCoords g.X d) :
    S.aform h k = ∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y *
      inner ℝ (S.e x (siteL x h)) (S.e y (siteL y k)) := by
  simp only [aform, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

theorem aform_symm (hA : (g.A S.D.φ S.D.incoming.K).transpose = g.A S.D.φ S.D.incoming.K)
    (h k : EuclidCoords g.X d) : S.aform h k = S.aform k h := by
  rw [aform_apply, aform_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [real_inner_comm, show g.A S.D.φ S.D.incoming.K y x = g.A S.D.φ S.D.incoming.K x y from
    congrFun (congrFun hA x) y]

theorem quad_eq_aform (z : EuclidCoords g.X d) :
    S.D.quad S.E (euclidSite z) = S.aform z z / 2 := by
  rw [aform_apply]
  rfl

theorem aform_jets : Bg.HasPolynomialJets (fun z => S.aform z z / 2) := by
  have h : Function.HasTemperateGrowth (fun z : EuclidCoords g.X d => S.aform z z) :=
    S.aform.bilinear_hasTemperateGrowth Function.HasTemperateGrowth.id'
      Function.HasTemperateGrowth.id'
  refine polynomialJets_of_temperate ?_
  have e : (fun z => S.aform z z / 2) = fun z => S.aform z z * (2⁻¹ : ℝ) := by
    funext z
    rw [div_eq_mul_inv]
  rw [e]
  exact h.mul (Function.HasTemperateGrowth.const _)

theorem W_fun : S.D.W S.V S.E = fun z => S.rest z + S.aform z z / 2 := by
  funext z
  rw [W_eq, quad_eq_aform]
  rfl

theorem W_jets : Bg.HasPolynomialJets (S.D.W S.V S.E) := by
  rw [W_fun]
  exact Bg.Homotopy.jets_add S.rest_jets S.aform_jets

theorem hasFDerivAt_form (B : EuclidCoords g.X d →L[ℝ] EuclidCoords g.X d →L[ℝ] ℝ)
    (hB : ∀ h k, B h k = B k h) (z : EuclidCoords g.X d) :
    HasFDerivAt (fun z => B z z / 2) (B z) z := by
  have h := (B.hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_mul (2⁻¹ : ℝ)
  have e : (fun z => B z z / 2) = fun z => (2⁻¹ : ℝ) * B z (id z) := by
    funext w
    rw [id, div_eq_inv_mul]
  rw [e]
  refine h.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, _root_.add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_id', id, ContinuousLinearMap.flip_apply,
    smul_eq_mul, hB v z]
  ring

theorem fderiv_W (hA : (g.A S.D.φ S.D.incoming.K).transpose = g.A S.D.φ S.D.incoming.K)
    (z : EuclidCoords g.X d) :
    fderiv ℝ (S.D.W S.V S.E) z = fderiv ℝ S.rest z + S.aform z := by
  rw [W_fun]
  exact ((S.rest_jets.1.differentiable (by simp) z).hasFDerivAt.add
    (hasFDerivAt_form S.aform (S.aform_symm hA) z)).fderiv

theorem fderiv2_W (hA : (g.A S.D.φ S.D.incoming.K).transpose = g.A S.D.φ S.D.incoming.K)
    (z h k : EuclidCoords g.X d) :
    fderiv ℝ (fderiv ℝ (S.D.W S.V S.E)) z h k =
      fderiv ℝ (fderiv ℝ S.rest) z h k + S.aform h k := by
  have e : fderiv ℝ (S.D.W S.V S.E) = fun z => fderiv ℝ S.rest z + S.aform z :=
    funext fun z => S.fderiv_W hA z
  have h2 : ContDiff ℝ 2 S.rest :=
    S.rest_jets.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ S.rest) z :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  rw [e, (hd.hasFDerivAt.fun_add S.aform.hasFDerivAt).fderiv]
  rfl

/-- The function of `conditionalJet` for the remainder. -/
theorem remainder_eventually (z : EuclidCoords g.X d) :
    (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => conditionalRemainder S.D S.V S.E V' p.2) p.1)
      =ᶠ[𝓝 (S.base, z)] fun p => S.outer (p.1, S.cutMap p.2) := by
  obtain ⟨q, hq, _, _⟩ := S.domain z
  have hc : ContinuousAt (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      (p.1, S.cutMap p.2)) (S.base, z) :=
    continuousAt_fst.prodMk (S.cutMap_contDiff.continuous.continuousAt.comp continuousAt_snd)
  have h1 : ∀ᶠ p in 𝓝 (S.base, z), ∀ Y : g.Y, (p : (g.Y → Amb (d+1)) × _).1 Y ≠ 0 := by
    rw [eventually_all]
    intro Y
    exact ((continuous_apply Y).comp continuous_fst).continuousAt.eventually_ne
      (ne_zero_of_mem_unit_sphere (S.V Y))
  have h2 : ∀ᶠ p in 𝓝 (S.base, z), ∀ x : g.X,
      S.spinMap ((p : (g.Y → Amb (d+1)) × EuclidCoords g.X d).1, S.cutMap p.2) x ≠ 0 := by
    rw [eventually_all]
    intro x
    have hs : ContinuousAt S.spinMap (S.base, S.cutMap z) := by
      have hu : ‖S.cutMap z x‖ < 1 :=
        (S.norm_cutMap z x).trans_lt (by linarith [S.tau_lt, S.tau_pos])
      refine continuousAt_pi.mpr fun x => ?_
      have hw : ContinuousAt (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => r.2 x)
          (S.base, S.cutMap z) := ((continuous_apply x).comp continuous_snd).continuousAt
      have hP : ContinuousAt (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => S.predAt r.1 x)
          (S.base, S.cutMap z) :=
        (S.predAt_contDiffAt x).continuousAt.comp_of_eq continuousAt_fst rfl
      have hv : ContinuousAt (fun r : (g.Y → Amb (d+1)) × (g.X → Amb d) => S.e x (r.2 x))
          (S.base, S.cutMap z) := (S.e x).continuous.continuousAt.comp hw
      have hne : (1 : ℝ) + inner ℝ (S.D.pred S.V x) (S.predAt S.base x) ≠ 0 := by
        rw [predAt_base, real_inner_self_eq_norm_sq, norm_pred]
        norm_num
      unfold spinMap frameAt transport
      exact (((continuousAt_const.sub (hw.norm.pow 2)).sqrt).smul hP).add
        (hv.sub (((hP.inner hv).div (continuousAt_const.add (continuousAt_const.inner hP))
          hne).smul (continuousAt_const.add hP)))
    have h0 : S.spinMap (S.base, S.cutMap z) x ≠ 0 := by
      have h := hq x
      change (q x : Amb (d+1)) = S.D.q S.V S.E z x at h
      rw [spinMap_base, ← h]
      exact ne_zero_of_mem_unit_sphere (q x)
    have := ((continuousAt_apply x _).comp (hs.comp_of_eq hc rfl)).eventually_ne h0
    exact this
  filter_upwards [h1, h2] with p hp hs
  rw [normalizedExtension, dite_eq_left hp]
  set V' : Config g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hp Y) with hV'
  have hP : ∀ x, S.D.pred V' x = S.predAt p.1 x := fun x => rfl
  have hF : S.D.localFrame S.V S.E V' = S.frameAt p.1 := by
    funext x u
    rfl
  have hQ : S.D.q V' (S.D.localFrame S.V S.E V') p.2 = S.spinMap (p.1, S.cutMap p.2) := by
    rw [hF]
    funext x
    rfl
  have h3 : normalizedExtension (fun q => S.D.incoming.U q + g.Wzero S.D.φ q V')
      (S.spinMap (p.1, S.cutMap p.2)) =
      normalizedExtension S.D.incoming.U (S.spinMap (p.1, S.cutMap p.2)) +
        ∑ Y, ‖hat (p.1 Y) - hat (∑ x, g.Q S.D.φ Y x •
          hat (S.spinMap (p.1, S.cutMap p.2) x))‖ ^ 2 / 2 := by
    unfold normalizedExtension
    rw [dite_eq_left hs, dite_eq_left hs]
    rfl
  have h4 : S.D.quad (S.frameAt p.1) (S.cutMap p.2) =
      (∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y *
        inner ℝ (S.frameAt p.1 x (S.cutMap p.2 x)) (S.frameAt p.1 y (S.cutMap p.2 y))) / 2 := rfl
  change normalizedExtension (fun q => S.D.incoming.U q + g.Wzero S.D.φ q V')
      (S.D.q V' (S.D.localFrame S.V S.E V') p.2) +
    S.D.quad (S.D.localFrame S.V S.E V') (euclidSite p.2) -
    S.D.quad (S.D.localFrame S.V S.E V') (S.cutMap p.2) +
    (∑ x, Real.log (1 - ‖S.cutMap p.2 x‖ ^ 2)) / (2 * S.D.b) -
    S.D.quad (S.D.localFrame S.V S.E V') (euclidSite p.2) = _
  rw [hQ, h3, hF, h4]
  unfold outer
  ring

end Setup

end SigmaModel.ConditionalConvexity
