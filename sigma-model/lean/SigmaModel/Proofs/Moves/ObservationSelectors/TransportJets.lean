module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Transport
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSitewise
public import SigmaModel.Proofs.Hist.Smooth.Jets
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Tools.Jet.Composition

/-!
# Uniform jets of observation transport for CompactObservationSelectors
P2:L1710–1714, L1722.

Convex block averages preserve a common jet bound. Smooth mean transport is then applied on
a fixed compact set of two means and one observation.
-/

public section

namespace SigmaModel.CompactObservationSelectors

open Filter Set SigmaModel.Compact SigmaModel.MovesMixture SigmaModel.LiftFlatScore

noncomputable section

private theorem mean_jet {X E : Type*} [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {a : E} {F : X → E → Amb n} {B : ℝ} (hB : 0 ≤ B)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1)
    (hF : ∀ x, JetAt m (F x) a B) :
    JetAt m (fun v => ∑ x, w x • F x v) a B := by
  apply (JetAt.sum Finset.univ (fun x _ => (hF x).smul (w x))).mono
  simp only [Real.norm_of_nonneg (hw _)]
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hB h₁

private theorem mean_norm_le {X : Type*} [Fintype X] {n : ℕ}
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1)
    (F : X → Amb n) (hF : ∀ x, ‖F x‖ ≤ 1) : ‖∑ x, w x • F x‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans h₁)
  rw [norm_smul, Real.norm_of_nonneg (hw x)]
  exact mul_le_of_le_one_right (hw x) (hF x)

private theorem normalizedExtension_at_site {X : Type*} {n : ℕ}
    (F : Config X n → Config X n) (x : X) :
    normalizedExtension (fun q => (F q x : Amb n)) =
      fun v => normalizedExtension (fun q y => (F q y : Amb n)) v x := by
  funext v
  unfold normalizedExtension
  split_ifs <;> rfl

private theorem hats_jet {n m : ℕ} :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Z : Type) [Fintype Z] (q : Config Z n) (z : Z),
      JetAt m (fun v : Z → Amb n => hat (v z)) (fun x => (q x : Amb n)) K := by
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : Amb n => v) ({0}ᶜ : Set (Amb n)) :=
    contDiffOn_id
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) ({0}ᶜ : Set (Amb n)) :=
    ((hi.norm ℝ fun _ h => h).inv fun _ h => norm_ne_zero_iff.mpr h).smul hi
  obtain ⟨K, hK, h⟩ := HistoryRuleSmooth.exists_sitewise_jet_bound _ hs m
  refine ⟨K, hK, fun Z _ q z => ⟨?_, h Z _ (fun x => norm_eq_of_mem_sphere (q x)) z⟩⟩
  have ho := (isOpen_compl_singleton (x := (0 : Amb n))).mem_nhds
    (show (q z : Amb n) ∈ ({0}ᶜ : Set (Amb n)) from spin_ne _)
  let P : (Z → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj z
  have h := (hs.contDiffAt ho).comp (fun x => (q x : Amb n)) P.contDiff.contDiffAt
  exact h.of_le (by simp)

private theorem jets_of_component {Z : Type} [Fintype Z] {n m : ℕ} {A : ℝ}
    {F : Config Z n → Config Z n} (hF : smoothBound (fun q z => (F q z : Amb n)) m A)
    (q : Config Z n) (z : Z) :
    JetAt m (fun v => normalizedExtension (fun q z => (F q z : Amb n)) v z)
      (fun x => (q x : Amb n)) (max 0 A) := by
  have hq := isOpen_ambientChart_univ'.mem_nhds (coe_mem_ambientChart q)
  have hJ : JetAt m (normalizedExtension (fun q z => (F q z : Amb n)))
      (fun x => (q x : Amb n)) A :=
    ⟨(hF.1.contDiffAt hq).of_le (by simp), hF.2 q⟩
  exact (hJ.map (ContinuousLinearMap.proj z)).mono
    ((mul_le_of_le_one_left hJ.nonneg (HistoryRuleSmooth.norm_proj_le z)).trans (le_max_right _ _))

/-- Uniform smoothness of a fine map lifted by mean transport. Its fine component is supplied as
a map of the joint spin product. The bound depends on its jet bound and the transport only. -/
theorem lift_smoothBound {n : ℕ} (M : MeanTransport n) (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (g : Grid) (φ : ℝ → ℝ), IsBump φ →
      ∀ (f : Config g.X n ≃ Config g.X n),
        smoothBound (fun q x =>
          (stateMap (triangular f (fun _ => Equiv.refl (Config g.Y n))) q x : Amb n))
          m A → smoothBound (fun q x => (stateMap (M.lift φ f) q x : Amb n)) m D := by
  obtain ⟨K, hK, hhat⟩ := hats_jet (n := n) (m := m)
  let F₀ : (Amb n × Amb n) × Amb n → Amb n := fun u => M.T u.1 u.2
  have h₀ : ContDiff ℝ (⊤ : ℕ∞) F₀ :=
    (M.smooth.comp contDiff_fst).clm_apply contDiff_snd
  obtain ⟨C, hC, hcomp⟩ := Tools.jetAt_comp_compact.{0} m
    (g := F₀) (isCompact_closedBall (0 : (Amb n × Amb n) × Amb n) 1)
    (fun x _ => (h₀.contDiffAt (x := x)).of_le (by simp))
  let D := max A (C * (max K A) ^ m)
  have hD : 1 ≤ D := (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀
    (hK.trans (le_max_left K A)))).trans (le_max_right _ _)
  refine ⟨D, hD, fun g φ hφ f hf => ?_⟩
  let Z := g.X ⊕ g.Y
  let F : Config Z n → Config Z n := stateMap (triangular f (fun _ => Equiv.refl _))
  let G := normalizedExtension (fun q x => (F q x : Amb n))
  let m₀ (Y : g.Y) (v : Z → Amb n) := ∑ x, g.Q φ Y x • hat (v (.inl x))
  let m₁ (Y : g.Y) (v : Z → Amb n) := ∑ x, g.Q φ Y x • G v (.inl x)
  let V : Set (Z → Amb n) := ambientChart (Set.univ : Set (Config Z n))
  have hQ (Y : g.Y) : ∑ x, g.Q φ Y x ≤ 1 := by
    simp only [Grid.Q, ← Finset.sum_div]
    by_cases h : ∑ z : g.X, g.raw φ Y z = 0 <;> simp [h]
  have hhatCD (z : Z) : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : Z → Amb n => hat (v z)) V :=
    ((ContinuousLinearMap.proj z : (Z → Amb n) →L[ℝ] Amb n).contDiff.contDiffOn.norm ℝ
      fun v hv => hv.1 z).inv (fun v hv => norm_ne_zero_iff.mpr (hv.1 z))
      |>.smul (ContinuousLinearMap.proj z : (Z → Amb n) →L[ℝ] Amb n).contDiff.contDiffOn
  have hread (Y : g.Y) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => ((m₀ Y v, m₁ Y v), hat (v (.inr Y)))) V := by
    refine (ContDiffOn.prodMk (ContDiffOn.prodMk ?_ ?_) (hhatCD _))
    · exact ContDiffOn.sum fun x _ => (hhatCD (.inl x)).const_smul _
    · exact ContDiffOn.sum fun x _ => ((contDiffOn_pi.mp hf.1) (.inl x)).const_smul _
  refine smoothBound_pi (zero_le_one.trans hD) fun z => ?_
  have hcomp₀ (q : Config Z n) (z : Z) :
      G (fun x => (q x : Amb n)) z = F q z := by
    unfold G
    rw [CompactLocalCentres.normalizedExtension_coe]
  cases z with
  | inl x =>
    have e : (fun q : Config Z n => (stateMap (M.lift φ f) q (.inl x) : Amb n)) =
        fun q => (F q (.inl x) : Amb n) := by
      funext q
      rw [stateMap, M.lift_apply]
      rfl
    rw [e, smoothBound, normalizedExtension_at_site]
    refine ⟨contDiffOn_pi.mp hf.1 (.inl x), fun q j hj => ?_⟩
    exact ((jets_of_component hf q (.inl x)).norm_le j hj).trans
      ((max_eq_right hA).le.trans (le_max_left _ _))
  | inr Y =>
    let J := fun v : Z → Amb n => ((m₀ Y v, m₁ Y v), hat (v (.inr Y)))
    have he : Set.EqOn (normalizedExtension (fun q => (stateMap (M.lift φ f) q (.inr Y) : Amb n)))
        (F₀ ∘ J) V := by
      intro v hv
      rw [normalizedExtension, dite_eq_left hv.1]
      simp only [stateMap, MeanTransport.lift_apply, joinState, Sum.elim_inr,
        MeanTransport.carry_apply, MeanTransport.spin_coe, F₀, Function.comp_apply, J]
      simp only [m₀, m₁, G, normalizedExtension, dite_eq_left hv.1, Grid.mean]
      rfl
    refine ⟨(h₀.comp_contDiffOn (hread Y)).congr he, fun q j hj => ?_⟩
    let v := fun x => (q x : Amb n)
    have h₁ := fun x => hhat Z q (.inl x : Z)
    have h₂ := fun x => (jets_of_component hf q (.inl x)).mono (max_eq_right hA).le
    have hj₀ := mean_jet (zero_le_one.trans hK) (g.Q φ Y) (CompactMargins.Q_nonneg g hφ Y) (hQ Y) h₁
    have hj₁ := mean_jet hA (g.Q φ Y) (CompactMargins.Q_nonneg g hφ Y) (hQ Y) h₂
    have hjv : JetAt m J v (max K A) := by
      have h : K ≤ max K A := le_max_left _ _
      exact (hj₀.pair hj₁).pair ((hhat Z q (.inr Y)).mono h) |>.mono (max_self _).le
    have hJ : J v ∈ Metric.closedBall (0 : (Amb n × Amb n) × Amb n) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hhv : ∀ z, hat (v z) = v z := fun z => by
        change ‖(q z : Amb n)‖⁻¹ • (q z : Amb n) = q z
        rw [norm_eq_of_mem_sphere, inv_one, one_smul]
      simp only [J, Prod.norm_def, max_le_iff, hhv, m₀, m₁]
      exact ⟨⟨mean_norm_le (CompactMargins.Q_nonneg g hφ Y) (hQ Y) _
        (fun x => (norm_eq_of_mem_sphere (q (.inl x))).le),
        mean_norm_le (CompactMargins.Q_nonneg g hφ Y) (hQ Y) _
          (fun x => by rw [hcomp₀]; exact (norm_eq_of_mem_sphere (F q (.inl x))).le)⟩,
        (norm_eq_of_mem_sphere (q (.inr Y))).le⟩
    have hos := isOpen_ambientChart_univ'.mem_nhds (coe_mem_ambientChart q)
    have he' : normalizedExtension (fun q => (stateMap (M.lift φ f) q (.inr Y) : Amb n))
        =ᶠ[nhds v] F₀ ∘ J := Filter.eventually_of_mem hos he
    have h := (hcomp hjv hJ).congr he'
    rw [max_eq_right (hK.trans (le_max_left _ _))] at h
    exact (h.norm_le j hj).trans (le_max_right _ _)

end
end SigmaModel.CompactObservationSelectors
