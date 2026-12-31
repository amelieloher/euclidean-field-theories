module

public import SigmaModel.Proofs.Stiff.ModifiedPairMoments.Moments
import SigmaModel.Proofs.Stiff.RegularSize.MixedEnvelope
import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain
import SigmaModel.Proofs.Stiff.RegularJets.Assembly
import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Moments

/-! # The regular and history pieces of ModifiedPairMoments, P2:L2684–2693. -/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.RegularSizeEstimate SigmaModel.RegularJetEstimate
open scoped ENNReal NNReal

namespace SigmaModel.ModifiedPairMoments

noncomputable section

variable {g : Grid} {d m : ℕ} {D : ConditionalData g d}
  {V₀ V₁ : Config g.Y (d+1)} {E₀ E₁ : Frame d g.X}

local notation "P" => (PairLabel g d → ℝ)
local notation "Z" => EuclidCoords g.X d

private theorem exp_decay {r s x y : ℝ} (hrs : r ≤ s) (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-s*y) ≤ Real.exp (-r*x) := by
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul, neg_le_neg_iff] using mul_le_mul hrs hxy hx hs

private theorem block_label_in_range (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) {Y : g.Y}
    (hY : Y ∈ J.map Prod.fst ++ C.map (fun c => g.index c.1)) :
    ∃ i : Fin (mixedLabels J C).length, blockLabel g ((mixedLabels J C).get i).1 = Y := by
  have h := (mixed_basis_labels J C).2.2
  rw [List.map_map] at h
  change Y ∈ J.map Prod.fst ++ C.map (g.index ∘ Prod.fst) at hY
  rw [← h] at hY
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hY
  obtain ⟨i,rfl⟩ := List.get_of_mem ha
  exact ⟨i,rfl⟩

/-- An affine interpolation inherits the endpoint bounds under any law with the given moments. -/
theorem affine_bounds (H₀ : Endpoint D V₀ E₀) (H₁ : Endpoint D V₁ E₁)
    (F₀ F₁ : Config g.Y (d+1) → Z → ℝ)
    (h₀ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V₀ F₀)) (H₀.U ×ˢ univ))
    (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (endpoint V₁ F₁)) (H₁.U ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {μ : Measure Z} {p : ℝ≥0} {r X Y H : ℝ}
    (hr : 0 ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hw : ∀ U : g.Y, MemLp (fun z => siteWeight r z U) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => siteWeight r z U) ≤ H)
    (hsize : ∀ z m, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
      let W := X * siteWeight r z (blockLabel g (I i)) *
        Real.exp (-r * diameter (blockLabel g ∘ I))
      |conditionalJet F₀ V₀ z I v| ≤ W ∧ |conditionalJet F₁ V₁ z I v| ≤ W)
    (hdiff : ∀ z m, 1 ≤ m → m ≤ 7 → ∀ (I : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
      |conditionalJet F₁ V₁ z I v - conditionalJet F₀ V₀ z I v| ≤
        Y * siteWeight r z (blockLabel g (I i)) * Real.exp (-r *
          (diameter (blockLabel g ∘ I) + changedDist V₀ V₁ (blockLabel g (I i))))) :
    PairJetBounds V₀ V₁ (blend (endpoint V₀ F₀) (endpoint V₁ F₁)) t μ p (X*H) (Y*H) r := by
  have hs (z : Z) :
      ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (blend (endpoint V₀ F₀) (endpoint V₁ F₁)))
        (pairPoint g d t,z) := by
    apply blend_smooth
    · rw [increments_point]
      exact h₀.contDiffAt ((H₀.isOpen.prod isOpen_univ).mem_nhds ⟨H₀.zero_mem,trivial⟩)
    · rw [increments_point]
      exact h₁.contDiffAt ((H₁.isOpen.prod isOpen_univ).mem_nhds ⟨H₁.zero_mem,trivial⟩)
  apply pair_bounds_of_weight hX hY hs hw
  · intro J C h1 h8 ls U hU W hW z
    let B := mixedLabels J C
    let I (i : Fin B.length) := (B.get i).1
    let v (i : Fin B.length) := (B.get i).2
    obtain ⟨hlen, hv, _⟩ := mixed_basis_labels J C
    obtain ⟨i,hi⟩ := block_label_in_range J C hU
    obtain ⟨j,hj⟩ := block_label_in_range J C hW
    have hIJ : siteDist U W ≤ diameter (blockLabel g ∘ I) := by
      rw [← hi, ← hj]
      exact siteDist_le_diameter' (blockLabel g ∘ I) i j
    have hl : B.length = J.length+C.length := hlen
    obtain ⟨hs₀,hs₁⟩ := hsize z B.length (hl ▸ h1) (hl ▸ h8) I v hv i
    have he := (endpoint_blend_jets H₀ H₁ F₀ F₁ h₀ h₁ J C t z).1
    rw [he]
    set M := X * siteWeight r z (blockLabel g (I i)) *
      Real.exp (-r * diameter (blockLabel g ∘ I)) with hM
    calc
      _ ≤ (1-t)*M + t*M := by
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
          exact add_le_add (mul_le_mul_of_nonneg_left hs₀ (sub_nonneg.mpr ht'))
            (mul_le_mul_of_nonneg_left hs₁ ht))
      _ = M := by ring
      _ ≤ _ := by
        rw [hM]
        change X * siteWeight r z (blockLabel g ((B.get i).1)) * _ ≤ _
        rw [hi, mul_right_comm X]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_decay le_rfl hr (by positivity) (by exact_mod_cast hIJ))
            hX) ((weight_ge_one r z U).trans' (by norm_num))
  · intro J C h1 h7 ls U hU W hW Q hQ z
    let B := mixedLabels J C
    let I (i : Fin B.length) := (B.get i).1
    let v (i : Fin B.length) := (B.get i).2
    obtain ⟨hlen, hv, _⟩ := mixed_basis_labels J C
    obtain ⟨i,hi⟩ := block_label_in_range J C hU
    obtain ⟨j,hj⟩ := block_label_in_range J C hW
    obtain ⟨k,hk⟩ := block_label_in_range J C hQ
    have hIJ : siteDist U W ≤ diameter (blockLabel g ∘ I) := by
      rw [← hi, ← hj]
      exact siteDist_le_diameter' (blockLabel g ∘ I) i j
    have hl : B.length = J.length+C.length := hlen
    have hbd := hdiff z B.length (hl ▸ h1) (hl ▸ h7) I v hv k
    rw [(endpoint_blend_jets H₀ H₁ F₀ F₁ h₀ h₁ J C t z).2]
    refine hbd.trans ?_
    change Y * siteWeight r z (blockLabel g ((B.get k).1)) * Real.exp (-r *
      (diameter (blockLabel g ∘ I) + changedDist V₀ V₁ (blockLabel g ((B.get k).1)))) ≤ _
    rw [hk, mul_right_comm Y]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_decay le_rfl hr
        (add_nonneg (by positivity) (change_nonneg V₀ V₁ Q))
        (add_le_add (show (siteDist U W : ℝ) ≤ diameter (blockLabel g ∘ I) by exact_mod_cast hIJ)
          le_rfl)) hY)
      ((weight_ge_one r z Q).trans' (by norm_num))

/-- Enlarge the cutoff loss and use one common, slower exponential rate. -/
theorem normalize_envelope {r s K τ x y f : ℝ} {I : Fin m → g.X ⊕ g.Y} {W : g.Y} {z : Z}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : m ≤ 8) (hr : r ≤ s) (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : |f| ≤ K * cutLoss τ z I * siteWeight s z W * Real.exp (-s*y)) :
    |f| ≤ (K*(τ^8)⁻¹) * siteWeight r z W * Real.exp (-r*x) := by
  refine h.trans ?_
  have hW := weight_anti hr z W
  have hL := cutLoss_le hτ hτ' hm z I
  have hW0 : 0 ≤ siteWeight s z W := zero_le_one.trans (weight_ge_one s z W)
  have hB : 0 ≤ K*(τ^8)⁻¹ := by positivity
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hL hK) hW hW0 hB)
    (exp_decay hr hs hx hxy) (Real.exp_nonneg _)
    (mul_nonneg hB (zero_le_one.trans (weight_ge_one r z W)))

/-- A larger budget or a slower nonnegative rate preserves the pair estimates. -/
theorem pair_bounds_mono {F : P → Z → ℝ} {μ : Measure Z} {p : ℝ≥0} {t r s X Y X' Y' : ℝ}
    (hb : PairJetBounds V₀ V₁ F t μ p X Y s) (hrs : r ≤ s) (hs : 0 ≤ s)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X ≤ X') (hy : Y ≤ Y') :
    PairJetBounds V₀ V₁ F t μ p X' Y' r := by
  intro J C h ls
  obtain ⟨h1,h2⟩ := hb J C h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨hf,hfB⟩ := h1 hm
    exact ⟨hf, fun U hU W hW => (hfB U hU W hW).trans
      (mul_le_mul hx (exp_decay hrs hs (by positivity) le_rfl) (Real.exp_nonneg _)
        (hX.trans hx))⟩
  · obtain ⟨hf,hfB⟩ := h2 hm
    exact ⟨hf, fun U hU W hW Q hQ => (hfB U hU W hW Q hQ).trans
      (mul_le_mul hy (exp_decay hrs hs
        (add_nonneg (by positivity) (change_nonneg V₀ V₁ Q)) le_rfl) (Real.exp_nonneg _)
        (hY.trans hy))⟩

private theorem pair_bounds_scale {F : P → Z → ℝ} {μ : Measure Z} {p : ℝ≥0} {t r X Y s : ℝ}
    (hb : PairJetBounds V₀ V₁ F t μ p X Y r) (hs : |s| ≤ 1)
    (hF : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (pairPoint g d t,z)) :
    PairJetBounds V₀ V₁ (fun u z => s * F u z) t μ p X Y r := by
  have scaled (J : List (PairLabel g d ⊕ EuclidCoord g.X d)) :
      euclidMixed (fun u z => s * F u z) J (pairPoint g d t) =
        fun z => s * euclidMixed F J (pairPoint g d t) z :=
    funext fun z => mixed_scale (hF z) s J
  have hbLp (f : Z → ℝ) : euclidLp μ p (fun z => s * f z) ≤ euclidLp μ p f := by
    rw [GaussianFreeEnergy.euclidLp_const_mul' p s f]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hs
  intro J C h ls
  obtain ⟨h1,h2⟩ := hb J C h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨hf,hfB⟩ := h1 hm
    dsimp only
    rw [euclidJet, scaled]
    exact ⟨hf.const_smul s, fun U hU W hW => (hbLp _).trans (hfB U hU W hW)⟩
  · obtain ⟨hf,hfB⟩ := h2 hm
    dsimp only
    rw [euclidJet, scaled]
    exact ⟨hf.const_smul s, fun U hU W hW Q hQ => (hbLp _).trans (hfB U hU W hW Q hQ)⟩

/-- Add the regular, history, and penalty estimates under the modified law. -/
theorem combine (H₀ : Endpoint D V₀ E₀) (H₁ : Endpoint D V₁ E₁) (hvalid : D.tests.Valid)
    {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (N : ℕ) {μ : Measure Z}
    {p : ℝ≥0} (hp : 1 ≤ p) (hb : 1 ≤ D.b) {Xr Yr Xh Yh Xp Yp : ℝ}
    (hreg : PairJetBounds V₀ V₁ (regularPair D V₀ V₁ E₀ E₁) t μ p Xr Yr r)
    (hhist : PairJetBounds V₀ V₁ (historyPair D V₀ V₁ E₀ E₁) t μ p Xh Yh r)
    (hpen : PairJetBounds V₀ V₁ (D.pairPenalty V₀ V₁ E₀ E₁ N) t μ p Xp Yp r) :
    PairJetBounds V₀ V₁ (D.pairFamily V₀ V₁ E₀ E₁ (some N)) t μ p
      (Xr+Xh+Xp) (Yr+Yh+Yp) r := by
  let R := regularPair D V₀ V₁ E₀ E₁
  let H := historyPair D V₀ V₁ E₀ E₁
  let T := fun u z => (-D.b⁻¹) * H u z
  have hR (z : Z) : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry R) (pairPoint g d t,z) := by
    apply blend_smooth
    · rw [increments_point]
      exact H₀.regular_smooth.contDiffAt ((H₀.isOpen.prod isOpen_univ).mem_nhds
        ⟨H₀.zero_mem,trivial⟩)
    · rw [increments_point]
      exact H₁.regular_smooth.contDiffAt ((H₁.isOpen.prod isOpen_univ).mem_nhds
        ⟨H₁.zero_mem,trivial⟩)
  have hH (z : Z) : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry H) (pairPoint g d t,z) := by
    apply blend_smooth
    · rw [increments_point]
      exact H₀.history_smooth.contDiffAt ((H₀.isOpen.prod isOpen_univ).mem_nhds
        ⟨H₀.zero_mem,trivial⟩)
    · rw [increments_point]
      exact H₁.history_smooth.contDiffAt ((H₁.isOpen.prod isOpen_univ).mem_nhds
        ⟨H₁.zero_mem,trivial⟩)
  have hs : |(-D.b⁻¹)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hb
  have hT := pair_bounds_scale hhist hs hH
  have he (J : List (PairLabel g d ⊕ EuclidCoord g.X d)) (z : Z) :
      euclidMixed (fun u z => R u z + T u z) J (pairPoint g d t) z =
        euclidMixed R J (pairPoint g d t) z + euclidMixed T J (pairPoint g d t) z :=
    mixed_add J (hR z) ((hH z).const_smul (-D.b⁻¹))
  have hbulk := pair_bounds_add hp hreg hT (fun J => funext (he J))
  apply pair_bounds_add hp hbulk hpen
  intro J
  funext z
  change _ = euclidMixed (fun u z => R u z + T u z) J (pairPoint g d t) z + _
  rw [he, mixed_scale (hH z)]
  exact pair_decomposed_jet H₀ H₁ hvalid ht ht' N z J

/-- History jets may use the same coordinate weight as the regular jets. -/
theorem normalize_history_envelope {r s K τ y f : ℝ}
    {I : Fin m → g.X ⊕ g.Y} {W : g.Y} {z : Z}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : m ≤ 8) (hr : r ≤ s) (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hy : 0 ≤ y)
    (h : |f| ≤ K * cutLoss τ z I * Real.exp (-s*y)) :
    |f| ≤ (K*(τ^8)⁻¹) * siteWeight r z W * Real.exp (-r*y) := by
  apply normalize_envelope hτ hτ' hm hr hs hK hy le_rfl
  have hnn : 0 ≤ K * cutLoss τ z I := by
    unfold cutLoss
    split_ifs <;> positivity
  exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hnn
    (weight_ge_one s z W)) (Real.exp_nonneg _))

end
end SigmaModel.ModifiedPairMoments
