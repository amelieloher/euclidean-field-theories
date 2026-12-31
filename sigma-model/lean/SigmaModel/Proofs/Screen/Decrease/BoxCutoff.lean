module
public import SigmaModel.Proofs.Screen.Decrease.Complex
public import SigmaModel.Proofs.Screen.Interior.Cutoff
public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence
public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.Screen.Interior.Boundary
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances

/-! Existence and support of the real cutoff test of L6015–L6022. -/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenInterior

theorem complexForms_exists (h : FormComplexify.Stmt) {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] : Nonempty (ComplexForms ν) := by
  obtain ⟨C,hbij,hae,hnorm,_⟩ := h ι n 0 ν
  refine ⟨⟨C,hbij,hae,hnorm,?_⟩⟩
  intro p
  obtain ⟨C',_,hae',_,hgraph⟩ := h ι n p ν
  have he : C' = C := by
    funext j V
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hae j V, hae' j V] with q hq hq'
    apply PiLp.ext
    intro I
    exact (hq' I).trans (hq I).symm
  rw [he] at hgraph
  exact hgraph

/-- Real multiplication by a cutoff bounded by one is contractive on one-forms. -/
theorem label_norm_le {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (χ : ι → ℝ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (Y V : FormSp ℝ ν 1) (h : IsLabelMul (fun l => χ (l 0)) Y V) : ‖V‖ ≤ ‖Y‖ := by
  have he : ‖V.val‖ ≤ ‖Y.val‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h] with q hq
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro I _
    rw [show V.val q I = χ (I 0).1 * Y.val q I from hq I,
      norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχ _).1]
    exact pow_le_pow_left₀ (mul_nonneg (hχ _).1 (norm_nonneg _)) (by
      simpa using mul_le_mul_of_nonneg_right (hχ (I 0).1).2
        (norm_nonneg (Y.val q I))) 2
  exact he

/-- The conditional law is a constant shift of the pair potential. -/
theorem box_law {n t w : ℕ} (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) :
    ∃ k : ℝ, condLaw β X η = expLaw
      (fun u => pairPotential β (bondCount Subtype.val) (exteriorField X η) u + k) := by
  obtain ⟨k,hk⟩ := (LawInstances.proof n t w hn β).1 X η
  exact ⟨k, by simpa using hk (fun _ => 0) continuous_const⟩

/-- A cutoff of the residual belongs to the joint form domain. -/
theorem cutoff_exists {n t w : ℕ} (hn : 3 ≤ n) (β h : ℝ) (hβ : 0 < β) (hh : 1 ≤ h)
    (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (η : Config (Site t w) n) :
    let ν := condLaw β X η
    let χ := screenInteriorCutoff X h
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => A)
    let Y := (boxPair β h X U η).fst
    ∃ V : FormSp ℝ ν 1, ∃ D : PairSp ℝ ν 0,
      IsLabelMul (fun l : Fin 1 → X => χ (l 0)) Y V ∧
      WithLp.toLp 2 (V,D) ∈ hodgeGraph ℝ ν (fun _ => h / √β) 0 ∧ ‖V‖ ≤ ‖Y‖ := by
  intro ν χ U Y
  let w : X → ℝ := fun _ => h / √β
  let uc := cls ν (rotArr (𝕜 := ℝ) (fun _ : X => 1) (fun _ => A))
  have hU : boxCls β X U η = uc := by
    unfold boxCls uc U
    congr 1
    funext q I
    simp only [boxArr, rotArr, oneArr, glue_of_mem q η (I 0).1.property]
  have hY : Y = (minPair (extGraph ℝ ν w 1) uc).fst := by
    unfold Y boxPair
    rw [hU]
  let := isProbabilityMeasure_condLaw (by omega : 0 < n) β X η
  obtain ⟨k,hk⟩ := box_law (by omega : 0 < n) β X η
  have hν : ν = scoreLaw β (bondCount Subtype.val) (exteriorField X η) (fun _ => k) := hk
  have hw : ∀ x, w x ≠ 0 :=
    fun _ => (div_pos (by linarith) (Real.sqrt_pos.2 hβ)).ne'
  let : IsFiniteMeasure (scoreLaw β (bondCount Subtype.val) (exteriorField X η)
      (fun _ => k)) := hν ▸ inferInstance
  have hboundary := rotation_boundary_graph RotationDivergence.proof β
    (h / √β) k (div_pos (by linarith) (Real.sqrt_pos.2 hβ)).ne'
    (bondCount Subtype.val) (exteriorField X η) boxBond_symm A hA
  rw [← hν] at hboundary
  obtain ⟨f,df,hδ,_,_⟩ := hboundary
  have hδ' : GraphAdjoint (extGraph ℝ ν w 0) Y f := by
    rw [hY]
    exact residual_adj w uc f hδ
  obtain ⟨V,hV⟩ := exists_labelMul (fun x : X => χ x) Y
  obtain ⟨V₂,hV₂⟩ := exists_labelMul (fun x : X => χ x^2) Y
  have hlocal := LocalisationPair.proof ℝ X n 0 (by omega) β
    (bondCount Subtype.val) (exteriorField X η) (fun _ => k) ∅ boxBond_symm
    contDiff_const (fun _ _ _ => rfl) w hw (fun l : Fin 1 → X => χ (l 0))
    (fun σ l => by
      have hs : σ 0 = 0 := by omega
      rw [Function.comp_apply, hs])
    (fun _ hx => hx.elim)
  have hlocal' : ∀ (Y V V₂ : FormSp ℝ (expLaw
      (fun u => pairPotential β (bondCount Subtype.val) (exteriorField X η) u + k)) 1)
      (f : FormSp ℝ (expLaw
        (fun u => pairPotential β (bondCount Subtype.val) (exteriorField X η) u + k)) 0)
      (T : FormSp ℝ (expLaw
        (fun u => pairPotential β (bondCount Subtype.val) (exteriorField X η) u + k)) 2),
      GraphAdjoint (extGraph ℝ _ w 0) Y f →
      WithLp.toLp 2 (Y,T) ∈ extGraph ℝ _ w 1 →
      IsLabelMul (fun l : Fin 1 → X => χ (l 0)) Y V →
      IsLabelMul (fun l : Fin 1 → X => χ (l 0)^2) Y V₂ →
      ∃ D : PairSp ℝ (expLaw
        (fun u => pairPotential β (bondCount Subtype.val) (exteriorField X η) u + k)) 0,
        WithLp.toLp 2 (V,D) ∈ hodgeGraph ℝ _ w 0 := by
    intro Y V V₂ f T hf hT hV hV₂
    obtain ⟨f₁,_,T₁,_,hf₁,hT₁,_,_,_⟩ := hlocal Y V V₂ f T hf hT hV hV₂
    exact ⟨WithLp.toLp 2 (f₁,T₁),hf₁,hT₁⟩
  rw [← hk] at hlocal'
  have hpair : WithLp.toLp 2 (Y,(minPair (extGraph ℝ ν w 1) uc).snd) ∈
      extGraph ℝ ν w 1 := by
    rw [hY]
    exact FormCalc.Response.minPair_mem _ _
  obtain ⟨D,hD⟩ := hlocal' Y V V₂ f _ hδ' hpair hV hV₂
  exact ⟨V,D,hV,hD,
    label_norm_le (fun x : X => χ x) (fun x => cutoff_range X h x) Y V hV⟩

end SigmaModel.ScreenDecrease
