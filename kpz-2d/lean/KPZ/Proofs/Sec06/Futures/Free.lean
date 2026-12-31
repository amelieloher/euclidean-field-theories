module

public import KPZ.Proofs.Sec06.Futures.Operators
public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Sec06.Futures.ProductLaw
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Sec05.Trial.Recursion

/-! The free value of the zeroth coefficient in Lemma 6.7. -/

open MeasureTheory Set KPZ.Trial KPZ.Foundations
open scoped ENNReal

namespace KPZ.Futures

private noncomputable def heatLaw (s : ℝ) : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal (heatKernel s x)

private theorem heatLaw_prob {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (heatLaw s) := by
  constructor
  rw [heatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : Integrable (heatKernel s) volume :=
    (HeightHeat.kernel_integrable hs (0 : Plane)).congr (ae_of_all _ fun x => by
      simp only [heatKernel, zero_sub, norm_neg])
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (HeightHeat.kernel_pos hs x).le)]
  have he := HeightHeat.kernel_mass hs (0 : Plane)
  simp only [zero_sub, heatKernel, norm_neg] at he
  simp only [heatKernel, he, ENNReal.ofReal_one]

private theorem freeTransfer_integral (hFree : Foundations.FreePositionTransfer.Stmt) {l : ℝ≥0∞}
    (hl : 1 ≤ l) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : f ∈ unitTests l n) :
    let G := freeTransfer l 1 (1+T) f
    G ∈ unitTests l n ∧
      (∫ Z, G Z ∂Measure.pi (fun _ : Fin n => heatLaw (1+T))) =
        ∫ X, f X ∂Measure.pi (fun _ : Fin n => heatLaw 1) := by
  obtain ⟨hb,hm,hp,_,he,_⟩ := hFree l hl n 1 1 (1+T) one_pos le_rfl (by linarith)
    f hf.1 hf.2.1 hf.2.2
  refine ⟨⟨hm,hp,hb⟩, ?_⟩
  rw [integral_map (measurable_project l n).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_project l n).aemeasurable hf.1.aestronglyMeasurable] at he
  change (∫ Z, (freeTransfer l 1 (1+T) f ∘ projectPositions l) Z
    ∂Measure.pi (fun _ : Fin n => heatLaw (1+T))) =
      ∫ X, (f ∘ projectPositions l) X ∂Measure.pi (fun _ : Fin n => heatLaw 1) at he
  rwa [periodic_comp_project hp, periodic_comp_project hf.2.1] at he

private theorem group_freeLaw {n₀ n₁ n₂ r₁ r₂ : ℕ} (T : ℝ) :
    let shape : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    (∀ i : Fin n₀, observationFreeLaw T (shape.group ⟨i, by change _ < n₀+0+n₁+n₂; omega⟩) =
      heatLaw (1+T)) ∧
    (∀ i : Fin n₁, observationFreeLaw T
      (shape.group ⟨n₀+i, by change _ < n₀+0+n₁+n₂; omega⟩) = heatLaw 1) ∧
    (∀ i : Fin n₂, observationFreeLaw T
      (shape.group ⟨n₀+n₁+i, by change _ < n₀+0+n₁+n₂; omega⟩) = heatLaw 1) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp [ObservationShape.group, observationFreeLaw, heatLaw, i.isLt]
  · have hh : ¬ n₀+(i:ℕ) < n₀ := by omega
    have hh' : n₀+(i:ℕ) < n₀+n₁ := by omega
    simp [ObservationShape.group, observationFreeLaw, heatLaw, hh, hh']
  · have hh : ¬ n₀+n₁+(i:ℕ) < n₀ := by omega
    have hh' : ¬ n₀+n₁+(i:ℕ) < n₀+n₁ := by omega
    simp [ObservationShape.group, observationFreeLaw, heatLaw, hh, hh']

private theorem integral_prod_joinBlocks {n₀ n₁ n₂ : ℕ} (μ : Fin (n₀+n₁+n₂) → Measure Plane)
    [∀ i, IsFiniteMeasure (μ i)] {g : (Fin (n₀+n₁+n₂) → Plane) → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ X, |g X| ≤ M) :
    (∫ Z, g Z ∂Measure.pi μ) =
      ∫ X₀, ∫ X₁, ∫ X₂, g (joinBlocks (X₀,X₁,X₂))
        ∂Measure.pi (fun j : Fin n₂ => μ ⟨n₀+n₁+j, by omega⟩)
        ∂Measure.pi (fun j : Fin n₁ => μ ⟨n₀+j, by omega⟩)
        ∂Measure.pi (fun j : Fin n₀ => μ ⟨j, by omega⟩) := by
  rw [← joinBlocks_law μ, integral_map (measurable_joinBlocks _ _ _).aemeasurable hg.aestronglyMeasurable]
  have hg' : Measurable (fun z => g (joinBlocks (n₀ := n₀) (n₁ := n₁) (n₂ := n₂) z)) :=
    hg.comp (measurable_joinBlocks n₀ n₁ n₂)
  rw [integral_prod _ (Trial.integrable_bounded hg' (fun z => hM (joinBlocks z)))]
  apply integral_congr_ae
  filter_upwards with X₀
  exact integral_prod _ (Trial.integrable_bounded
    (hg'.comp (measurable_const.prodMk measurable_id)) (fun z => hM (joinBlocks (X₀,z))))

private theorem integrate_two_transfers {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (p₁ q₁ : Measure A) (p₂ q₂ : Measure B) [IsFiniteMeasure p₁] [IsFiniteMeasure q₁]
    [IsFiniteMeasure p₂] [IsFiniteMeasure q₂] (F g G : A → B → ℝ)
    (hGm : Measurable (Function.uncurry G)) (hgm : Measurable (Function.uncurry g))
    (hGb : ∀ a b, |G a b| ≤ 1) (hgb : ∀ a b, |g a b| ≤ 1)
    (h₁ : ∀ b, (∫ a, G a b ∂p₁) = ∫ a, g a b ∂q₁)
    (h₂ : ∀ a, (∫ b, g a b ∂p₂) = ∫ b, F a b ∂q₂) :
    (∫ a, ∫ b, G a b ∂p₂ ∂p₁) = ∫ a, ∫ b, F a b ∂q₂ ∂q₁ := by
  calc
    _ = ∫ b, ∫ a, G a b ∂p₁ ∂p₂ := integral_integral_swap
      (Trial.integrable_bounded hGm (fun z => hGb z.1 z.2))
    _ = ∫ b, ∫ a, g a b ∂q₁ ∂p₂ := integral_congr_ae (ae_of_all _ h₁)
    _ = ∫ a, ∫ b, g a b ∂p₂ ∂q₁ := (integral_integral_swap
      (Trial.integrable_bounded hgm (fun z => hgb z.1 z.2))).symm
    _ = _ := integral_congr_ae (ae_of_all _ h₂)

private theorem two_transfer_integral (hFree : Foundations.FreePositionTransfer.Stmt) {l : ℝ≥0∞}
    (hl : 1 ≤ l) {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ : ℕ}
    {f : (Fin (n₀+n₁+n₂) → Plane) → ℝ} (hf : f ∈ unitTests l (n₀+n₁+n₂))
    (X : Fin n₀ → Plane) :
    let S := 1+T
    (∫ Z₁, ∫ Z₂, freeTransfer l 1 S
      (fun Y₁ => freeTransfer l 1 S (fun Y₂ => f (joinBlocks (X,Y₁,Y₂))) Z₂) Z₁
        ∂Measure.pi (fun _ : Fin n₂ => heatLaw S)
        ∂Measure.pi (fun _ : Fin n₁ => heatLaw S)) =
    ∫ Y₁, ∫ Y₂, f (joinBlocks (X,Y₁,Y₂))
        ∂Measure.pi (fun _ : Fin n₂ => heatLaw 1)
        ∂Measure.pi (fun _ : Fin n₁ => heatLaw 1) := by
  let S := 1+T
  let p n := Measure.pi (fun _ : Fin n => heatLaw S)
  let q n := Measure.pi (fun _ : Fin n => heatLaw 1)
  have hp : IsProbabilityMeasure (heatLaw S) := heatLaw_prob (by dsimp [S]; linarith)
  have hq : IsProbabilityMeasure (heatLaw 1) := heatLaw_prob one_pos
  let F (Y₁ : Fin n₁ → Plane) (Y₂ : Fin n₂ → Plane) := f (joinBlocks (X,Y₁,Y₂))
  let g (Y₁ : Fin n₁ → Plane) := freeTransfer l 1 S (F Y₁)
  let G (Z₂ : Fin n₂ → Plane) := freeTransfer l 1 S (fun Y₁ => g Y₁ Z₂)
  have hFm : Measurable (Function.uncurry F) :=
    hf.1.comp ((measurable_joinBlocks _ _ _).comp (measurable_const.prodMk measurable_id))
  have hg (Y₁ : Fin n₁ → Plane) : F Y₁ ∈ unitTests l n₂ := by
    refine ⟨Measurable.of_uncurry_left hFm, ?_, ?_⟩
    · exact periodic_joinBlocks_second hf.2.1 X Y₁
    · exact fun Y₂ => hf.2.2 (joinBlocks (X,Y₁,Y₂))
  have hgm : Measurable (Function.uncurry g) :=
    Trial.measurable_freeTransfer_param l (r := fun _ => 1) (t := fun _ => S)
      (f := F) measurable_const measurable_const hFm
  have hb (Y : Fin n₁ → Plane) (Z : Fin n₂ → Plane) : |g Y Z| ≤ 1 :=
    (freeTransfer_integral hFree hl hT (hg Y)).1.2.2 Z
  have hG (Z₂ : Fin n₂ → Plane) : (fun Y₁ => g Y₁ Z₂) ∈ unitTests l n₁ := by
    have hm : Measurable (fun Y₁ => g Y₁ Z₂) :=
      hgm.comp (measurable_id.prodMk (measurable_const (a := Z₂)))
    refine ⟨hm, fun β hβ Y => ?_, fun Y => hb Y Z₂⟩
    have he : F (Y+β) = F Y :=
      funext (fun W => periodic_joinBlocks_first hf.2.1 X W β hβ Y)
    have he' : g (Y+β) = g Y := congrArg (freeTransfer l 1 S) he
    exact congrFun he' Z₂
  have hgm' : Measurable (fun z : (Fin n₂ → Plane) × (Fin n₁ → Plane) => g z.2 z.1) :=
    hgm.comp (measurable_swap (α := Fin n₂ → Plane) (β := Fin n₁ → Plane))
  have hGm : Measurable (Function.uncurry G) :=
    Trial.measurable_freeTransfer_param l (r := fun _ => 1) (t := fun _ => S)
      (f := fun (Z₂ : Fin n₂ → Plane) (Y₁ : Fin n₁ → Plane) => g Y₁ Z₂)
      measurable_const measurable_const hgm'
  have hm : Measurable (fun z : (Fin n₁ → Plane) × (Fin n₂ → Plane) => G z.2 z.1) := by
    change Measurable (Function.uncurry G ∘ Prod.swap)
    exact hGm.comp measurable_swap
  let hp₁ : IsFiniteMeasure (p n₁) := Measure.pi.instIsFiniteMeasure _
  let hp₂ : IsFiniteMeasure (p n₂) := Measure.pi.instIsFiniteMeasure _
  let hq₁ : IsFiniteMeasure (q n₁) := Measure.pi.instIsFiniteMeasure _
  let hq₂ : IsFiniteMeasure (q n₂) := Measure.pi.instIsFiniteMeasure _
  exact @integrate_two_transfers _ _ _ _ (p n₁) (q n₁) (p n₂) (q n₂)
    hp₁ hq₁ hp₂ hq₂ F g (fun X Y => G Y X) hm hgm
    (fun Z₁ Z₂ => (freeTransfer_integral hFree hl hT (hG Z₂)).1.2.2 Z₁) hb
    (fun Z₂ => (freeTransfer_integral hFree hl hT (hG Z₂)).2)
    (fun Y₁ => (freeTransfer_integral hFree hl hT (hg Y₁)).2)

/-- The order-zero coefficient takes the common free input to the free observation. -/
public theorem futureCoefficientRow_zero (hFree : Foundations.FreePositionTransfer.Stmt)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T)
    {n₀ n₁ n₂ r₁ r₂ : ℕ} (b : ℕ → ℕ → ℕ → ℝ) (hb : b 0 0 0 = 1)
    {f : (Fin (n₀+n₁+n₂) → Plane) → ℝ} (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    let shape : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    (∫ Z, futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ 0 b f Z
      ∂Measure.pi (fun _ : Fin (n₀+n₁+n₂) => observationFreeLaw T 0)) =
      observationFreeIntegral l T shape f := by
  have hh (Z : Fin (n₀+n₁+n₂) → Plane) :
      futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ 0 b f Z =
        (r₁.factorial : ℝ) * r₂.factorial *
          futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ 0 0 r₁ r₂ 0 (by omega) f Z := by
    simp [futureCoefficientRow, hb]
  let shape : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
  change _ = observationFreeIntegral l T shape f
  simp_rw [hh]
  by_cases h₁ : r₁ = 0
  swap
  · simp [futureProfileRow, profileTrialTest, h₁, observationFreeIntegral, shape]
  by_cases h₂ : r₂ = 0
  swap
  · simp [futureProfileRow, profileTrialTest, h₁, h₂, observationFreeIntegral, shape, freeTransfer]
  subst r₁
  subst r₂
  let S := 1+T
  let p n := Measure.pi (fun _ : Fin n => heatLaw S)
  let q n := Measure.pi (fun _ : Fin n => heatLaw 1)
  have hp : IsProbabilityMeasure (heatLaw S) := heatLaw_prob (by dsimp [S]; linarith)
  have hq : IsProbabilityMeasure (heatLaw 1) := heatLaw_prob one_pos
  have hbound {n : ℕ} (D : ℕ → ℝ) (g : (Fin n → Plane) → ℝ) (hg : g ∈ unitTests l n) :
      IsPeriodicTest l (profileTrialTest η d l 1 D g 0 T 0) ∧
        ∀ Y, |profileTrialTest η d l 1 D g 0 T 0 Y| ≤ 1 := by
    have h := (freeTransfer_integral hFree hl hT hg).1
    exact ⟨h.2.1,h.2.2⟩
  obtain ⟨hrowm, _, hrowb⟩ := futureProfileRow_bound η hd hd₁ (zero_lt_one.trans_le hl) hlt
    D₁ D₂ hD₁ hD₂ hT (q₁ := 0) (q₂ := 0) (r₁ := 0) (r₂ := 0) (a := 0) (by omega)
    one_pos (hbound D₁) (hbound D₂) f hf
  simp only [one_mul] at hrowb
  have hgLaw := group_freeLaw (n₀ := n₀) (n₁ := n₁) (n₂ := n₂) (r₁ := 0) (r₂ := 0) T
  have hfinite (i : Fin (n₀+n₁+n₂)) :
      IsFiniteMeasure (observationFreeLaw T (shape.group i)) := by
    unfold observationFreeLaw
    split_ifs with h
    · exact inferInstanceAs (IsFiniteMeasure (heatLaw S))
    · exact inferInstanceAs (IsFiniteMeasure (heatLaw 1))
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, observationFreeIntegral, shape, pow_zero]
  change (∫ Z, _ ∂p (n₀+n₁+n₂)) =
    ∫ X, f X ∂(Measure.pi (fun i => observationFreeLaw T (shape.group i))).map (projectPositions l)
  let μ : Fin (n₀+n₁+n₂) → Measure Plane := fun i => observationFreeLaw T (shape.group i)
  change _ = ∫ X, f X ∂(Measure.pi μ).map (projectPositions l)
  rw [integral_map (measurable_project _ _).aemeasurable hf.1.aestronglyMeasurable]
  change (∫ Z, _ ∂p (n₀+n₁+n₂)) =
    ∫ X, (f ∘ projectPositions l) X ∂Measure.pi (fun i => observationFreeLaw T (shape.group i))
  rw [periodic_comp_project hf.2.1]
  let R : (Fin (n₀+n₁+n₂) → Plane) → ℝ :=
    futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ 0 0 0 0 0 (by omega) f
  change (∫ Z, R Z ∂Measure.pi (fun _ : Fin (n₀+n₁+n₂) => heatLaw S)) =
    ∫ X, f X ∂Measure.pi μ
  have hleft := integral_prod_joinBlocks (n₀ := n₀) (n₁ := n₁) (n₂ := n₂)
    (fun _ => heatLaw S) (g := R) hrowm hrowb
  have hright := integral_prod_joinBlocks μ (g := f) hf.1 hf.2.2
  rw [hleft, hright]
  have h₀ (i : Fin n₀) : μ ⟨i, by omega⟩ = heatLaw (1+T) := hgLaw.1 i
  have h₁ (i : Fin n₁) : μ ⟨n₀+i, by omega⟩ = heatLaw 1 := hgLaw.2.1 i
  have h₂ (i : Fin n₂) : μ ⟨n₀+n₁+i, by omega⟩ = heatLaw 1 := hgLaw.2.2 i
  simp only [h₀, h₁, h₂]
  apply integral_congr_ae
  filter_upwards with X
  have hh' (Z₁ : Fin n₁ → Plane) (Z₂ : Fin n₂ → Plane) :
      futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ 0 0 0 0 0 (by omega) f
        (joinBlocks (n₀ := n₀) (n₁ := n₁) (n₂ := n₂) (X,Z₁,Z₂)) =
      freeTransfer l 1 S
        (fun Y₁ => freeTransfer l 1 S (fun Y₂ => f (joinBlocks (X,Y₁,Y₂))) Z₂) Z₁ := by
    simp only [futureProfileRow, profileTrialTest, ite_true, block_joinBlocks_initial,
      block_joinBlocks_first, block_joinBlocks_second, S]
  change (∫ Z₁, ∫ Z₂, R (joinBlocks (X,Z₁,Z₂)) ∂p n₂ ∂p n₁) = _
  simp_rw [R, hh']
  exact two_transfer_integral hFree hl hT hf X

end KPZ.Futures
