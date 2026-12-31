module

public import SigmaModel.Proofs.Screen.PairScore.Source
public import SigmaModel.Proofs.Screen.PairScore.Complex
public import SigmaModel.Proofs.Cost.ExteriorTwo.LocalTensor
public import SigmaModel.Proofs.Screen.PairScore.Telescope
public import SigmaModel.Proofs.Cost.ExteriorTwo.DualEnergy

/-! The separated rotation-score tensor at L5924–L5949. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace SigmaModel.ScreenPairScore

open FormCalc Bg CostExteriorTwo

variable {n t w : ℕ}

noncomputable section

/-- Supported rotation as a real form field. -/
@[expose] def rotation (D : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) :
    Config (Site t w) n → Idx (Site t w) n 1 → ℝ :=
  rotArr (fun x => if x ∈ D then 1 else 0) (fun _ => A)

theorem rotation_eq (D : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) :
    rotation D A = supportedField D A := by
  funext q I
  by_cases h : (I 0).1 ∈ D <;>
    simp [rotation, rotArr, supportedField, supportedRotation, oneArr, rotField, h]

theorem rotation_class (hn : 0 < n) (β : ℝ) (Q D : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (η : Config (Site t w) n) :
    IsClass (boxCls β Q (rotation D A) η) (boxArr Q (rotation D A) η) := by
  rw [rotation_eq]
  exact supportedRotation_class hn β Q D A hA η

theorem rotation_continuous (D : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (rotation D A) := by
  rw [rotation_eq]
  exact continuous_pi fun I => supportedRotation_continuous D A (I 0)

private theorem extend_rotation (Q : Fin 2 → Finset (Site t w))
    (D : Finset (Site t w)) (hD : D ⊆ Q 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (η : Config (Site t w) n) (q : Config (Finset.univ.biUnion Q) n)
    (I : Idx (Finset.univ.biUnion Q) n 1) :
    extendOne (regionInclusion Q 0)
      (fun J => (boxArr (𝕜 := ℝ) (Q 0) (rotation D A) η (q ∘ regionInclusion Q 0) J : ℂ)) (I 0) =
      (boxArr (𝕜 := ℝ) (Finset.univ.biUnion Q) (rotation D A) η q I : ℂ) := by
  classical
  rw [rotation_eq]
  let xi := I 0
  by_cases hx : xi.1.val ∈ Q 0
  · let y : Q 0 := ⟨xi.1, hx⟩
    have hy : Prod.map (regionInclusion Q 0) id (y, xi.2) = xi := by ext <;> rfl
    change extendOne (regionInclusion Q 0) _ xi = _
    rw [← hy]
    unfold extendOne
    have hinj : Function.Injective (Prod.map (regionInclusion Q 0) (id : Fin n → Fin n)) :=
      (regionInclusion_injective Q 0).prodMap Function.injective_id
    rw [hinj.extend_apply]
    simp only [boxArr, supportedField, oneArr]
    by_cases h : (y : Site t w) ∈ D
    · have he : (I 0).1.val = y.val := rfl
      have hi : (I 0).2 = xi.2 := rfl
      rw [he, hi]
      simp only [supportedRotation, h, ite_true, rotField]
      rw [glue_of_mem _ _ y.property]
      have hp := glue_of_mem q η (regionInclusion Q 0 y).property
      change glue (Finset.univ.biUnion Q) q η y.val = q (regionInclusion Q 0 y) at hp
      rw [hp]
      rfl
    · have he : (I 0).1.val = y.val := rfl
      simp [supportedRotation, he, h]
  · have hnot : xi ∉ range (Prod.map (regionInclusion Q 0) (id : Fin n → Fin n)) := by
      rintro ⟨z, hz⟩
      apply hx
      rw [← congrArg (fun x => x.1.val) hz]
      exact z.1.property
    change extendOne (regionInclusion Q 0) _ xi = _
    rw [extendOne, Function.extend_apply' _ _ _ hnot]
    have h : (I 0).1.val ∉ D := fun h => hx (hD h)
    simp [boxArr, supportedField, oneArr, supportedRotation, h]

/-- Product of the rotation and the scalar score on the two independent parts. -/
theorem score_restriction (Q : Fin 2 → Finset (Site t w))
    (D X : Finset (Site t w)) (hD : D ⊆ Q 0)
    (β : ℝ) (A A' : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (hS : ∀ q q' : Config (Site t w) n, (∀ x ∈ Q 1, q x = q' x) →
      screenBoxScore β X A f q = screenBoxScore β X A f q')
    (η : Config (Site t w) n) (q : Config (Finset.univ.biUnion Q) n)
    (I : Idx (Finset.univ.biUnion Q) n 1) :
    boxArr (Finset.univ.biUnion Q) (scoreField D X β A A' f) η q I =
    (screenBoxScore β X A f (glue (Q 1) (q ∘ regionInclusion Q 1) η) : ℂ) *
      extendOne (regionInclusion Q 0)
        (fun J => (boxArr (𝕜 := ℝ) (Q 0) (rotation D A') η
          (q ∘ regionInclusion Q 0) J : ℂ)) (I 0) := by
  rw [extend_rotation Q D hD A' η q I]
  have he := hS (glue (Finset.univ.biUnion Q) q η)
    (glue (Q 1) (q ∘ regionInclusion Q 1) η) (fun x hx => by
      rw [glue_of_mem _ _ hx]
      exact glue_of_mem q η (regionInclusion Q 1 ⟨x, hx⟩).property)
  by_cases h : (I 0).1.val ∈ D
  · simp only [boxArr, scoreField, rotation, rotArr, oneArr, h, ite_true, one_mul,
      RCLike.ofReal_real_eq_id, id_eq, rotField, Complex.ofReal_mul, he]
  · simp [boxArr, scoreField, rotation, rotArr, oneArr, h]

/-- The products and remainder in the shared tensor estimate, in the original real laws. -/
@[expose] def tensorBudgetScore {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {ν₁ : Measure (Config κ₁ n)} {ν₂ : Measure (Config κ₂ n)}
    (φ : FormSp ℝ ν₁ 1) (G : FormSp ℝ ν₂ 0) (v L : ℝ) (j : ℕ) : ℝ :=
  2 * (1 + L) * ∑ m ∈ Finset.range (j + 1), (L ^ m)⁻¹ *
    √(minCost (fun _ => v / L ^ m) φ * minCost (fun _ => v / L ^ m) G) +
    (L ^ j)⁻¹ * (‖φ‖ * ‖G‖)

/-- The tensor bound for a real rotation and a real scalar viewed in the complex form spaces. -/
private theorem tensor_energy_real (hRot : RotationScore.Stmt) (hC : FormComplexify.Stmt)
    {ι κ₁ κ₂ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (s₁ : κ₁ → ι) (s₂ : κ₂ → ι) (hs₁ : Function.Injective s₁)
    (hs₂ : Function.Injective s₂) (hc : IsCompl (range s₁) (range s₂))
    (U₁ : (κ₁ → Amb n) → ℝ) (U₂ : (κ₂ → Amb n) → ℝ)
    (hU₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) U₁) (hU₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) U₂)
    [IsFiniteMeasure (expLaw U₁)] [IsFiniteMeasure (expLaw U₂)]
    (W : Config κ₁ n → Idx κ₁ n 1 → ℝ) (g : Config κ₂ n → ℝ)
    (hW : IsClass (cls (expLaw U₁) W) W) (hg : MemLp g 2 (expLaw U₂))
    (hgc : MemLp (fun q => (g q : ℂ)) 2 (expLaw U₂))
    (v L : ℝ) (hv : 0 < v) (hL : 1 ≤ L) (j : ℕ) :
    let ν := expLaw fun u => U₁ (u ∘ s₁) + U₂ (u ∘ s₂)
    let F : FormSp ℂ ν 1 := cls ν fun q I =>
      (g (q ∘ s₂) : ℂ) * extendOne s₁ (fun J => (W (q ∘ s₁) J : ℂ)) (I 0)
    ∀ P : FormSp ℂ ν 1, hodgeEnergy (fun _ => v) P ≠ ⊤ →
      (∀ᵐ q ∂ν, ∀ I : Idx ι n 1, (I 0).1 ∈ range s₂ → P.val q I = 0) →
      ENNReal.ofReal (‖⟪F, P⟫_ℂ‖ ^ 2) ≤
        ENNReal.ofReal (tensorBudgetScore (cls (expLaw U₁) W) (funCls (expLaw U₂) g)
          v L j ^ 2) * hodgeEnergy (fun _ => v) P := by
  intro ν F P hP hsupport
  let Wc (q : Config κ₁ n) (I : Idx κ₁ n 1) := (W q I : ℂ)
  let gc (q : Config κ₂ n) := (g q : ℂ)
  have hWc := complex_cast_class hC _ W hW
  have hGc := complex_cast_class hC _ (fun q => funArr (g q)) (FormLinks.fun_isClass hg)
  have hNorm₁ : ‖cls (expLaw U₁) Wc‖ = ‖cls (expLaw U₁) W‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hWc.2.1
  have hNorm₂ : ‖funCls (expLaw U₂) gc‖ = ‖funCls (expLaw U₂) g‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hGc.2.1
  have hCost₁ (m : ℕ) : minCost (fun _ => v / L ^ m) (cls (expLaw U₁) Wc) =
      minCost (fun _ => v / L ^ m) (cls (expLaw U₁) W) := hWc.2.2 _
  have hCost₂ (m : ℕ) : minCost (fun _ => v / L ^ m) (funCls (expLaw U₂) gc) =
      minCost (fun _ => v / L ^ m) (funCls (expLaw U₂) g) := hGc.2.2 _
  apply le_mul_hodgeEnergy _ P hP (sq_nonneg _)
  intro T hT hTP
  have ht := (hRot ℂ ι κ₁ κ₂ n s₁ s₂ hs₁ hs₂ hc U₁ U₂ hU₁ hU₂
    (cls _ Wc) Wc gc hWc.1 hgc v hv T hT (by rw [hTP]; exact hsupport) L j hL).2
  change ‖⟪F, T.fst⟫_ℂ‖ ≤ _ at ht
  rw [hTP] at ht
  simp only [hCost₁, hCost₂, hNorm₁, hNorm₂] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by rw [mul_pow]; rfl)

/-- Apply the shared tensor estimate to the complexified fields. -/
theorem tensor_score_energy (hRot : RotationScore.Stmt) (hC : FormComplexify.Stmt)
    (hn : 0 < n) (β : ℝ) (Q : Fin 2 → Finset (Site t w))
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    (D X : Finset (Site t w)) (hD : D ⊆ Q 0)
    (A A' : Matrix (Fin n) (Fin n) ℝ) (ha' : A'.transpose = -A') (f : Site t w → ℝ)
    (hS : ∀ q q' : Config (Site t w) n, (∀ x ∈ Q 1, q x = q' x) →
      screenBoxScore β X A f q = screenBoxScore β X A f q')
    (η : Config (Site t w) n) (v L : ℝ) (hv : 0 < v) (hL : 1 ≤ L) (j : ℕ) :
    let Z := Finset.univ.biUnion Q
    let ν := condLaw β Z η
    let φ := boxCls β (Q 0) (rotation D A') η
    let G := funCls (condLaw β (Q 1) η)
      (fun q => screenBoxScore β X A f (glue (Q 1) q η))
    ∀ P : FormSp ℂ ν 1, hodgeEnergy (fun _ => v) P ≠ ⊤ →
      (∀ᵐ q ∂ν, ∀ I : Idx Z n 1, (I 0).1.val ∈ Q 1 → P.val q I = 0) →
      ENNReal.ofReal (‖⟪boxCls β Z (scoreField D X β A A' f) η, P⟫_ℂ‖ ^ 2) ≤
        ENNReal.ofReal (tensorBudgetScore φ G v L j ^ 2) * hodgeEnergy (fun _ => v) P := by
  intro Z ν φ G P hP hsupport
  have hLaw (i : Fin 2) : ∃ c : ℝ, condLaw β (Q i) η = expLaw fun u =>
      boxPotential β (Q i) η u + c := by
    obtain ⟨c, hc⟩ := (LawInstances.proof n t w hn β).1 (Q i) η
    exact ⟨c, by simpa [boxPotential] using hc (fun _ => 0) continuous_const⟩
  choose c hc using hLaw
  let U (i : Fin 2) (u : Q i → Amb n) := boxPotential β (Q i) η u + c i
  have hU (i : Fin 2) : ContDiff ℝ (↑(⊤ : ℕ∞)) (U i) :=
    (boxPotential_smooth β (Q i) η).add contDiff_const
  let s₁ := regionInclusion Q 0
  let s₂ := regionInclusion Q 1
  have hlaw : ν = expLaw (fun u => U 0 (u ∘ s₁) + U 1 (u ∘ s₂)) := by
    simpa only [Fin.sum_univ_two, s₁, s₂] using separated_expLaw hn β Q hd hsep η U
      (fun i => (hU i).continuous) (fun i => (hc i).symm)
  let W := boxArr (𝕜 := ℝ) (Q 0) (rotation D A') η
  let g (q : Config (Q 1) n) := screenBoxScore β X A f (glue (Q 1) q η)
  have hW : IsClass (cls (expLaw (U 0)) W) W := by
    let H (μ : Measure (Config (Q 0) n)) : Prop := IsClass (cls μ W) W
    change H (expLaw (U 0))
    rw [← hc 0]
    exact rotation_class hn β _ _ _ ha' η
  have hfin (i : Fin 2) : IsProbabilityMeasure (expLaw (U i)) := by
    rw [← hc i]
    exact isProbabilityMeasure_condLaw hn β _ η
  let : IsProbabilityMeasure (expLaw (U 0)) := hfin 0
  let : IsProbabilityMeasure (expLaw (U 1)) := hfin 1
  have hgcont : Continuous g := (box_score_continuous β X A f).comp (continuous_glue _ _)
  have hg : MemLp g 2 (expLaw (U 1)) :=
    hgcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgc : MemLp (fun q => (g q : ℂ)) 2 (expLaw (U 1)) :=
    (Complex.continuous_ofReal.comp hgcont).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let H (μ₁ : Measure (Config (Q 0) n)) (μ₂ : Measure (Config (Q 1) n))
      (μ : Measure (Config Z n)) : Prop :=
    ∀ P : FormSp ℂ μ 1, hodgeEnergy (fun _ => v) P ≠ ⊤ →
      (∀ᵐ q ∂μ, ∀ I : Idx Z n 1, (I 0).1.val ∈ Q 1 → P.val q I = 0) →
      ENNReal.ofReal (‖⟪cls μ (boxArr Z (scoreField D X β A A' f) η), P⟫_ℂ‖ ^ 2) ≤
        ENNReal.ofReal (tensorBudgetScore (cls μ₁ W) (funCls μ₂ g) v L j ^ 2) *
          hodgeEnergy (fun _ => v) P
  have hH : H (expLaw (U 0)) (expLaw (U 1))
      (expLaw fun u => U 0 (u ∘ s₁) + U 1 (u ∘ s₂)) := by
    intro P hP hp
    have he : boxArr Z (scoreField D X β A A' f) η =
        fun q I => (g (q ∘ s₂) : ℂ) *
          extendOne s₁ (fun J => (W (q ∘ s₁) J : ℂ)) (I 0) := by
      funext q I
      exact score_restriction Q D X hD β A A' f hS η q I
    rw [he]
    refine tensor_energy_real hRot hC s₁ s₂ (regionInclusion_injective Q 0)
      (regionInclusion_injective Q 1) (regionInclusion_compl Q (hd 0 1 (by decide)))
      (U 0) (U 1) (hU 0) (hU 1) W g hW hg hgc v L hv hL j P hP ?_
    filter_upwards [hp] with q hq I hi
    obtain ⟨y, hy⟩ := hi
    apply hq I
    rw [← hy]
    exact y.property
  rw [← hc 0, ← hc 1, ← hlaw] at hH
  exact hH P hP hsupport

end

end SigmaModel.ScreenPairScore


