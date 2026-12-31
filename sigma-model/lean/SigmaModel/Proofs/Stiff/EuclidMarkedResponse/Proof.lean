module

public import SigmaModel.Statements.Stiff.Marked
import SigmaModel.Proofs.Stiff.EuclidMarkedResponse.Envelope
import SigmaModel.Proofs.Euclid.Trees.Assembly
import SigmaModel.Proofs.Euclid.TreeSums.Summation
import SigmaModel.Proofs.Euclid.ParamFlow.MixedJet
import SigmaModel.Proofs.Euclid.Parameters.FamilyJets
import SigmaModel.Proofs.Euclid.Gibbs.Normalize

/-!
# EuclidMarkedResponse

The response to an interpolation parameter, b.clk-stationary-coupling, P2:L2625–2641 and
L2679–2694. `EuclidLogTree` with m+1 labels, one of them the interpolation, then
`EuclidMarkedTreeSummation` for the edged trees. The bare mean is bounded by the second moment
clause. A tree has at most 2(m+1) vertices and one of them carries the mark, so the bound is
linear in Y and of degree at most 2m+1 in X.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel

namespace EuclidMarkedResponse

/-- The integral under a probability measure is bounded by any Lp norm with p ≥ 1. -/
private theorem abs_integral_le_euclidLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0} {f : Ω → ℝ} (hp : 1 ≤ p) (hf : MemLp f (p : ℝ≥0∞) μ) :
    |∫ z, f z ∂μ| ≤ euclidLp μ p f := by
  have h1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hi : Integrable f μ := memLp_one_iff_integrable.mp (hf.mono_exponent h1)
  have h : eLpNorm f 1 μ ≤ eLpNorm f p μ :=
    eLpNorm_le_eLpNorm_of_exponent_le h1
  have h2 := ENNReal.toReal_mono hf.eLpNorm_ne_top h
  refine le_trans ?_ h2
  rw [← Real.norm_eq_abs, eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  exact norm_integral_le_integral_norm f

/-- Powers of X over all vertices but the marked one. -/
private theorem prod_marked {v m : ℕ} (hvm : v ≤ 2 * (m + 1)) {X Y : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (r : Fin v) :
    (∏ k, if r = k then Y else X) ≤ Y * (1 + X) ^ (2 * m + 1) := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ r), ite_eq_left rfl]
  refine mul_le_mul_of_nonneg_left ?_ hY
  have h : ∏ k ∈ univ.erase r, (if r = k then Y else X) = X ^ (v - 1) := by
    rw [prod_congr rfl fun k hk => ite_eq_right (ne_of_mem_erase hk).symm, prod_const,
      card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
  rw [h]
  exact (pow_le_pow_left₀ hX (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith) (by omega))

/-- The sum over all rooted trees of a common bound. -/
private theorem majorant_le {ι κ : Type} [Fintype ι] {d m : ℕ} (label : Fin m → κ)
    (Ker : ι → ι → ℝ) (A : List κ → List ι → ℝ) (H T : ℝ) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (h : ∀ v, 2 ≤ v → v ≤ 2 * m → ∀ (parent : Fin v → Fin v) (loc : Fin m → Fin v),
      EuclidTreeValid parent loc → euclidTreeWeight d parent loc label Ker A ≤ H ^ (v - 1) * T) :
    euclidTreeMajorant d label Ker A ≤
      (∑ v ∈ Icc 2 (2 * m), (v : ℝ) ^ (v + m) * H ^ (v - 1)) * T := by
  classical
  unfold euclidTreeMajorant
  rw [sum_mul]
  refine sum_le_sum fun v hv => ?_
  rw [mem_Icc] at hv
  calc
    _ ≤ ∑ _parent : Fin v → Fin v, ∑ _loc : Fin m → Fin v, H ^ (v - 1) * T := by
      refine sum_le_sum fun parent _ => sum_le_sum fun loc _ => ?_
      split_ifs with ht
      · exact h v hv.1 hv.2 parent loc ht
      · exact mul_nonneg (pow_nonneg hH _) hT
    _ = (v : ℝ) ^ (v + m) * H ^ (v - 1) * T := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, pow_add]
      ring

end EuclidMarkedResponse

open EuclidMarkedResponse

theorem EuclidMarkedResponse.proof : EuclidMarkedResponse.Stmt := by
  intro d m γ a M η offset scale Q hm hγ ha hM hη hoff hscale hQ
  set r := min η (euclidRate γ a M / scale) with hr
  set H := (d : ℝ) ^ 2 * (2 / γ) * Real.exp (r * offset) * Q ^ 2 with hH
  set N := ∑ v ∈ Icc 2 (2 * (m + 1)), (v : ℝ) ^ (v + (m + 1)) * H ^ (v - 1) with hN
  have hH0 : 0 ≤ H := by positivity
  have hN0 : 0 ≤ N := sum_nonneg fun v _ => mul_nonneg (by positivity) (pow_nonneg hH0 _)
  refine ⟨1 + N, by linarith, ?_⟩
  intro ι κ S _ _ _ _ _ _ fine site q b X Y U W hb hX hY hfam hcomp hq hlip ρ hmass θ hθ B hB
    μ p hjets label i
  have hμ : IsProbabilityMeasure μ :=
    (EuclidNormalize.proof d γ b (W θ) hb (hfam.2.1 θ hθ)).2.2.1
  have hmem : ∀ D C, MemLp (euclidJet W D C θ) (p : ℝ≥0∞) μ := fun D C =>
    (EuclidNormalize.proof d γ b (W θ) hb (hfam.2.1 θ hθ)).2.2.2 _
      (EuclidFamilyJets.proof d U W hfam.1 θ hθ D C) p
  have hp1 : 1 ≤ p := by
    have h : (1 : ℝ≥0) ≤ ((m + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_add_left 1 m
    calc (1 : ℝ≥0) ≤ 2 * 1 := by norm_num
      _ ≤ p := mul_le_mul' le_rfl h
  -- the finitely many norms
  set K := ∑ n ∈ range (m + 2), ∑ n' ∈ range (m + 2),
    ∑ f : Fin n → Option κ, ∑ g : Fin n' → EuclidCoord ι d,
      euclidLp μ p (euclidJet W (List.ofFn f) (List.ofFn g) θ) with hKdef
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hK : ∀ (D : List (Option κ)) (C : List (EuclidCoord ι d)), D.length + C.length ≤ m + 1 →
      euclidLp μ p (euclidJet W D C θ) ≤ K := fun D C h =>
    le_sum_lists (fun D C => euclidLp μ p (euclidJet W D C θ))
      (fun _ _ => ENNReal.toReal_nonneg) (m + 2) D C (by omega) (by omega)
  set site' : Option κ → S := fun o => o.elim (site (label i)) site with hsite'
  set label' : Fin (m + 1) → Option κ := Fin.cons none fun j => some (label j) with hlabel'
  -- the envelope for the response trees
  have hbound : EuclidJetBound b W θ (m + 1) (2 * ((m + 1 : ℕ) : ℝ≥0))
      (envelope site fine q X Y η K) := by
    refine ⟨envelope_nonneg hX hY hK0, fun D D' C C' hD hC => envelope_perm hD hC,
      fun D C h1 h2 => ⟨hmem D C, ?_⟩⟩
    change euclidLp μ p (euclidJet W D C θ) ≤ _
    unfold envelope
    split_ifs with hbad
    · exact hK D C h2
    rw [not_or, not_le] at hbad
    obtain ⟨hcount, hlone⟩ := hbad
    have hls : D.reduceOption.map site ++ C.map (fun c => fine c.1) =
        spatial site fine D (C.map Prod.fst) := by
      simp [spatial, Function.comp_def]
    have hlen : D.length = D.count none + D.reduceOption.length := by
      simpa using (perm_marks D).length_eq
    unfold envelope₀
    rw [ite_eq_right (not_le.mpr hcount)]
    by_cases hmark : none ∈ D
    · rw [ite_eq_left hmark]
      have hc : D.count none = 1 := by
        have := List.count_pos_iff.mpr hmark
        omega
      have hperm : D.Perm (none :: D.reduceOption.map some) := by
        have h := perm_marks D
        rwa [hc] at h
      have hne : 1 ≤ D.reduceOption.length + C.length := by
        by_contra h0
        have hD0 : D.reduceOption = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hC0 : C = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hD0, List.map_nil] at hperm
        exact hlone ⟨List.perm_singleton.mp hperm, by rw [hC0, List.map_nil]⟩
      have hj := ((hjets D.reduceOption C hne).2 (by omega)).2
      have hf : euclidJet W D C θ = euclidJet W (none :: D.reduceOption.map some) C θ :=
        funext fun z => EuclidParamFlowTools.jet_perm hfam.1.1 hfam.1.2.1 hperm
          (List.Perm.refl C) hθ z
      rw [← hf, hls] at hj
      refine le_exp_diameter_add_listMax hq ?_ hj
      rw [← hls]
      intro h0
      have := congrArg List.length h0
      simp only [List.length_append, List.length_map, List.length_nil] at this
      omega
    · rw [ite_eq_right hmark]
      have hc : D.count none = 0 := List.count_eq_zero.mpr hmark
      have hD : D = D.reduceOption.map some := eq_map_some hmark
      have hj := ((hjets D.reduceOption C (by omega)).1 (by omega)).2
      rw [← hD, hls] at hj
      refine le_exp_diameter ?_ hj
      rw [← hls]
      intro h0
      have := congrArg List.length h0
      simp only [List.length_append, List.length_map, List.length_nil] at this
      omega
  have hlist : List.ofFn label' = none :: List.ofFn fun k => some (label k) := by
    rw [List.ofFn_succ]
    simp [hlabel']
  have htree := EuclidLogTree.proof d γ a M b U W hb hfam θ hθ B hB m label'
    (envelope site fine q X Y η K) hbound
  rw [hlist] at htree
  -- the rate
  have hrate : 0 < euclidRate γ a M := by
    unfold euclidRate
    exact lt_min ha (Real.sqrt_pos.mpr (by positivity))
  have hr0 : 0 < r := lt_min hη (div_pos hrate hscale)
  have hρ : ρ = r / (4 * ((m + 1 : ℕ) : ℝ)) := rfl
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    positivity
  have hρη : ρ ≤ η := by
    have h : (1 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
      linarith
    rw [hρ]
    exact (div_le_self hr0.le h).trans (min_le_left _ _)
  set e := Real.exp (-ρ * q (site (label i))) with he
  set T := Y * (1 + X) ^ (2 * m + 1) * e with hT
  have hT0 : 0 ≤ T := by positivity
  -- the bare mean
  have hbare : |∫ z, euclidJet W (none :: List.ofFn fun k => some (label k)) [] θ z ∂μ| ≤ T := by
    have hmap : (List.ofFn label).map some = List.ofFn fun k => some (label k) := by
      rw [List.map_ofFn]
      rfl
    have hj := (hjets (List.ofFn label) [] (by simpa using hm)).2 (by simp)
    rw [hmap] at hj
    refine (abs_integral_le_euclidLp hp1 hj.1).trans ?_
    have hs : site (label i) ∈ (List.ofFn label).map site ++
        ([] : List (EuclidCoord ι d)).map (fun c => fine c.1) :=
      List.mem_append_left _ (List.mem_map.mpr ⟨label i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
    have h := hj.2 _ hs _ hs _ hs
    rw [dist_self, zero_add] at h
    refine h.trans (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity))
    · exact le_mul_of_one_le_right hY (one_le_pow₀ (by linarith))
    · refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hρη (hq _))
  -- the edged trees
  have hmaj : euclidTreeMajorant d label' (euclidKernel γ a M)
      (envelope site fine q X Y η K) ≤ N * T := by
    refine majorant_le label' _ _ H T hH0 hT0 fun v hv hvm parent loc ht => ?_
    have heq := weight_envelope_eq (site := site) (fine := fine) (q := q) (X := X) (Y := Y)
      (η := η) (K := K) (d := d) hv ht label (euclidKernel γ a M)
    rw [← hlabel'] at heq
    rw [heq]
    have hD : ∀ k : Fin v, 0 ≤ if loc 0 = k then Y else X := fun k => by
      split_ifs <;> assumption
    have hsum := EuclidMarkedTreeSummation.proof d v (m + 1) γ a M η offset scale Q fine site'
      none q (by omega) hv hγ ha hM hη hoff hscale hQ hcomp hq hlip hmass parent loc label' ht
      0 i.succ (fun j => by
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [hlabel']
        · simp [hlabel', Fin.succ_ne_zero]) (Fin.succ_ne_zero i)
      (envelope₀ site fine q X Y η) (fun k => if loc 0 = k then Y else X)
      hD (envelope₀_nonneg hX hY)
    refine (hsum fun k J C _ hmk _ => ?_).trans ?_
    swap
    have hq0 : q (site' (label' i.succ)) = q (site (label i)) := by
      simp [hlabel', hsite']
    rw [← hr, ← hH, hq0]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (prod_marked hvm hX hY (loc 0))
      (pow_nonneg hH0 _)) ?_ (Real.exp_nonneg _) (by positivity) |>.trans_eq
      (show H ^ (v - 1) * (Y * (1 + X) ^ (2 * m + 1)) * e = H ^ (v - 1) * T by
        rw [hT, mul_assoc])
    refine Real.exp_le_exp.mpr ?_
    rw [← hρ, neg_mul, neg_mul]
    refine neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) hρ0)
    exact EuclidTreeSums.diameter_nonneg _
    -- the envelope of one vertex
    intro xs extra
    have hxs : xs = spatial site fine J C := by
      simp only [xs]
      rw [spatial, hsite', filter_map_elim]
    unfold envelope₀
    by_cases h2 : 2 ≤ J.count none
    · rw [ite_eq_left h2]
      exact mul_nonneg (hD k) (Real.exp_nonneg _)
    rw [ite_eq_right h2]
    by_cases h1 : none ∈ J
    · have he : extra = listMax q xs := ite_eq_left h1
      rw [ite_eq_left h1, ite_eq_left (hmk.mp h1), he, hxs]
    · have he : extra = 0 := ite_eq_right h1
      rw [ite_eq_right h1, ite_eq_right (mt hmk.mpr h1), he, add_zero, hxs]
  -- the two parts together
  have h := abs_sub_abs_le_abs_sub
    (euclidParamPartial (fun u => euclidFreeEnergy b (W u))
      (none :: List.ofFn fun k => some (label k)) θ)
    (∫ z, euclidJet W (none :: List.ofFn fun k => some (label k)) [] θ z ∂μ)
  have hfinal : |euclidParamPartial (fun u => euclidFreeEnergy b (W u))
      (none :: List.ofFn fun k => some (label k)) θ| ≤ (1 + N) * T := by
    have h' := h.trans (htree.trans hmaj)
    linarith
  exact hfinal.trans_eq (by rw [hT]; ring)

end SigmaModel
