module

public import SigmaModel.Proofs.Screen.PairScore.TileBudget
public import SigmaModel.Proofs.Cost.ExteriorTwo.Localisation
public import SigmaModel.Proofs.Screen.Interior.InverseMeasurable

/-! L5918–L5933: the sum of the localized score estimates. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenPairScore

open FormCalc Bg CostExteriorTwo

variable {n t w : ℕ}

private theorem box_class (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) (V : Config (Site t w) n → Idx (Site t w) n 1 → ℂ)
    (hc : ∀ I, Continuous fun q => V q I)
    (hf : ∀ q, arr (boxArr X V η q) ∈ fibre ℂ q 1) :
    IsClass (boxCls β X V η) (boxArr X V η) := by
  have : IsProbabilityMeasure (condLaw β X η) := isProbabilityMeasure_condLaw hn β X η
  apply (FieldClass.proof ℂ X n 1 _).1
  · have hcont : Continuous fun q => arr (boxArr X V η q) := by
      apply (PiLp.continuous_toLp 2 _).comp
      exact continuous_pi fun I => continuous_const.mul ((hc _).comp (continuous_glue X η))
    exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact .of_forall hf

private theorem sum_class (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) {I : Type} [Fintype I]
    (V : I → Config (Site t w) n → Idx (Site t w) n 1 → ℂ)
    (hc : ∀ i J, Continuous fun q => V i q J)
    (hf : ∀ i q, arr (boxArr X (V i) η q) ∈ fibre ℂ q 1) :
    IsClass (boxCls β X (fun q J => ∑ i, V i q J) η) (boxArr X (fun q J => ∑ i, V i q J) η) := by
  apply box_class hn β X η _
  · intro J
    exact continuous_finsetSum _ fun i _ => hc i J
  · intro q
    have he : arr (boxArr X (fun q J => ∑ i, V i q J) η q) =
        ∑ i, arr (boxArr X (V i) η q) := by
      apply PiLp.ext
      intro J
      change _ = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Idx X n 1 => ℂ) J)
        (∑ i, arr (boxArr X (V i) η q))
      rw [map_sum]
      simp [arr, boxArr]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => hf i q

private theorem projection_mem {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (G : Submodule ℂ (WithLp 2 (E × K)))
    [G.HasOrthogonalProjection] (v : E) : minPair G v ∈ G :=
  G.starProjection_apply_mem (WithLp.toLp 2 (v, 0))

/-- Pass a dual energy bound to the squared inverse norm. -/
theorem inverse_of_energy (hdual : HodgeNormDual.Stmt)
    {ι : Type} [Fintype ι] {ν : Measure (Config ι n)} {p : ℕ}
    (s : ι → ℝ) (F : FormSp ℂ ν (p+1)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ V : FormSp ℂ ν (p+1), hodgeEnergy s V ≠ ⊤ →
      ENNReal.ofReal (‖⟪F,V⟫_ℂ‖^2) ≤ ENNReal.ofReal C * hodgeEnergy s V) :
    screenInverseSq s F ≤ C := by
  let G := hodgeGraph ℂ ν s p
  let m := minPair G F
  have hm : m ∈ G := projection_mem G F
  have hE : hodgeEnergy s m.fst ≤ ENNReal.ofReal (‖m‖^2) :=
    iInf_le_of_le m (iInf_le_of_le hm (iInf_le _ rfl))
  have ht := (h m.fst (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)).trans
    (mul_le_mul_right hE _)
  rw [← ENNReal.ofReal_mul hC] at ht
  have hsq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ht
  have hre := (hdual ℂ ι n p ν s F).2.2
  change (⟪F,m.fst⟫_ℂ).re = ‖m‖^2 at hre
  have hle' := Complex.re_le_norm ⟪F,m.fst⟫_ℂ
  rw [hre] at hle'
  have hle := pow_le_pow_left₀ (sq_nonneg ‖m‖) hle' 2
  have h' := hle.trans hsq
  change ‖m‖ ^ 2 ≤ C
  by_cases hz : ‖m‖ = 0
  · simpa [hz] using hC
  · exact (mul_le_mul_iff_of_pos_right (sq_pos_of_ne_zero hz)).mp (by
      simpa only [pow_two, mul_assoc] using h')

namespace TileData

/-- The single-tile dual estimate with a test selected by its label cutoff. -/
theorem local_dual (P : TileData t w) (hRot : RotationScore.Stmt)
    (hC : FormComplexify.Stmt) (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (A A' : Fin n × Fin n) (hA' : A' ∈ planes n)
    {L j : ℕ} (hL : 2 ≤ L) (hℓ : P.ℓ = L^j) (hcard : P.D.card = P.ℓ^2)
    (hne : P.D.Nonempty) (η : Config (Site t w) n)
    (U : Config (Site t w) n → Idx (Site t w) n 1 → ℂ)
    (hU : ∀ q I, tileCutoff P.D hne P.ℓ (I 0).1 = 0 → U q I = 0)
    (hUf : ∀ q, arr (boxArr (Finset.univ.biUnion P.regions) U η q) ∈ fibre ℂ q 1) :
    let Z := Finset.univ.biUnion P.regions
    let V := boxCls β Z U η
    hodgeEnergy (fun _ => (P.ℓ : ℝ)/√β) V ≠ ⊤ →
    ENNReal.ofReal (‖⟪boxCls β Z (scoreField P.D P.X β
      (planeGen A.1 A.2) (planeGen A'.1 A'.2) P.f) η,V⟫_ℂ‖^2) ≤
      ENNReal.ofReal (P.budget β A A' L j η) * hodgeEnergy (fun _ => (P.ℓ : ℝ)/√β) V := by
  intro Z V hV
  by_cases hm : MemLp (fun q => arr (boxArr Z U η q)) 2 (condLaw β Z η)
  · have hcl : IsClass V (boxArr Z U η) :=
      (FieldClass.proof ℂ Z n 1 _).1 _ hm (.of_forall hUf)
    have hs : ∀ᵐ q ∂condLaw β Z η, ∀ I : Idx Z n 1, (I 0).1.val ∈ P.I →
        V.val q I = 0 := by
      filter_upwards [hcl] with q hq I hI
      have hz : tileCutoff P.D hne P.ℓ (I 0).1.val = 0 := by
        by_contra h
        exact Finset.disjoint_left.mp P.disjoint_YI (P.cutoff_support hne _ h) hI
      have hu := hU (glue Z q η) (fun k => ((I k).1.val,(I k).2)) hz
      rw [show V.val q = arr (boxArr Z U η q) from hq]
      simp [arr, boxArr, hu]
    have ht := tensor_score_energy hRot hC hn β P.regions P.region_disjoint P.region_separated
      P.D P.X P.D_subset_Y (planeGen A.1 A.2) (planeGen A'.1 A'.2) (by
        simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]) P.f
      (P.score_depends β _) η ((P.ℓ : ℝ)/√β) (L : ℝ)
      (by have := P.side_pos; positivity) (by exact_mod_cast (show 1 ≤ L by omega)) j V hV hs
    exact ht.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (P.tensor_le_budget hn hβ A A' hA' hL hℓ hcard η)) _)
  · have hz : V = 0 := by
      change cls (condLaw β Z η) (boxArr Z U η) = 0
      rw [cls, dite_eq_right hm]
    simp [hz]

end TileData

/-- The conditional localization sum, with the tilewise tensor budgets already estimated. -/
theorem localise_tiles (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hRot : RotationScore.Stmt) (hC : FormComplexify.Stmt)
    {I : Type} [Fintype I] (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    {L J j : ℕ} (hL : 2 ≤ L) (hj : j ≤ J)
    (X : Finset (Site t w)) (P : I → TileData t w)
    (hX : ∀ i, (P i).X = X) (hℓ : ∀ i, (P i).ℓ = L^j)
    (hcard : ∀ i, (P i).D.card = ((P i).ℓ)^2) (hne : ∀ i, (P i).D.Nonempty)
    (hdis : ∀ i i', i ≠ i' → Disjoint (P i).D (P i').D)
    (A A' : Fin n × Fin n) (hA' : A' ∈ planes n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (hbudget : ∀ i, Integrable ((P i).budget β A A' L j) μ) :
    let V (q : Config (Site t w) n) I' := ∑ i, scoreField (P i).D X β
      (planeGen A.1 A.2) (planeGen A'.1 A'.2) (P i).f q I'
    (∫ η, screenBoxInverse β ((L : ℝ)^J) X V η ∂μ) ≤
      306 * ∑ i, ∫ η, (P i).budget β A A' L j η ∂μ := by
  intro V
  let r := (L : ℝ)^J
  let h := (L : ℝ)^j
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhr : h ≤ r := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hj
  let F (i : I) := scoreField (P i).D X β (planeGen A.1 A.2) (planeGen A'.1 A'.2) (P i).f
  let χ (i : I) (l : Fin 1 → Site t w) := tileCutoff (P i).D (hne i) (L^j) (l 0)
  let Y (i : I) := Finset.univ.biUnion (P i).regions
  let g (i : I) := (P i).budget β A A' L j
  have hY (i : I) : Y i ⊆ X := by rw [← hX i]; exact (P i).region_subset
  have hχ₁ (i : I) (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → Site t w) : χ i (l ∘ σ) = χ i l := by
    have hσ : σ 0 = 0 := Subsingleton.elim _ _
    simp [χ, hσ]
  have hχ₂ (i : I) (l : Fin 1 → Site t w) (hl : ∃ k, l k ∉ Y i) : χ i l = 0 := by
    obtain ⟨k,hk⟩ := hl
    have hk' : k = 0 := Subsingleton.elim _ _
    subst k
    by_contra h
    have hz := (P i).cutoff_support (hne i) (l 0) (by simpa [χ,hℓ i] using h)
    exact hk (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hz⟩)
  have hpos : 0 < L^j := pow_pos (by omega) _
  have hov := cutoff_overlap X hpos (fun i => (P i).D) hne
    (fun i => (P i).D_subset_Y.trans (by rw [← hX i]; exact (P i).Y_subset_X))
    (fun i => by rw [hcard i,hℓ i]) hdis
    (fun i x hx z hz => by rw [← hℓ i]; exact (P i).diameter x hx z hz)
  have hbud := cutoff_budgets hpos (fun i => (P i).D) hne hov
  have hχ₃ (l : Fin 1 → Site t w) : ∑ i, χ i l ^ 2 ≤ 25 := hbud.1 (l 0)
  have hχ₄ (x y : Site t w) (hxy : siteDist x y = 1) (l : Fin 0 → Site t w) :
      ∑ i, (χ i (Fin.cons x l) - χ i (Fin.cons y l))^2 ≤ (8/h)^2 := by
    simpa only [χ, Fin.cons_zero, h, Nat.cast_pow] using hbud.2 x y hxy
  have hF (i : I) (J' : Idx (Site t w) n 1) : Continuous fun q => F i q J' :=
    scoreField_continuous _ _ _ _ _ _ _
  have hfibre (i : I) (Z : Finset (Site t w)) (η : Config (Site t w) n) (q : Config Z n) :
      arr (boxArr Z (F i) η q) ∈ fibre ℂ q 1 :=
    scoreField_fibre _ _ _ _ _ _ (by
      simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]) _ _ _
  have hFχ (i : I) (q : Config (Site t w) n) (I' : Idx (Site t w) n 1)
      (hF' : F i q I' ≠ 0) : χ i (labels I') = 1 := by
    have hm : (I' 0).1 ∈ (P i).D := by
      by_contra h
      exact hF' (by simp [F,scoreField,h])
    exact tileCutoff_one _ _ _ hm
  have hg (i : I) (η : Config (Site t w) n) : 0 ≤ g i η :=
    (P i).budget_nonneg β A A' L j η
  have hfub (i : I) := (CondLawFubini.proof n t w (by omega) β μ X hμ ℝ _ (hbudget i))
  have hinv := ScreenInverseMeasurable.proof n t w 0 (by omega) β r hβ (hh.trans_le hhr)
    X V (fun I' => continuous_finsetSum _ (fun i _ => hF i I'))
  have hi : Integrable (screenBoxInverse β r X V) μ := by
    obtain ⟨hm,⟨C,hC'⟩,-⟩ := hinv
    exact Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun η => by
      rw [Real.norm_of_nonneg (show 0 ≤ screenBoxInverse β r X V η from sq_nonneg _)]
      exact hC' η)
  have hgint : ∀ᵐ η ∂μ, ∀ i, Integrable (fun q => g i (glue X q η)) (condLaw β X η) :=
    ae_all_iff.2 fun i => (hfub i).1
  have hpoint : ∀ᵐ η ∂μ, screenBoxInverse β r X V η ≤
      306 * ∑ i, ∫ q, g i (glue X q η) ∂condLaw β X η := by
    filter_upwards [hgint] with η hgi
    have hnonneg : 0 ≤ 306 * ∑ i, ∫ q, g i (glue X q η) ∂condLaw β X η :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => hg i _)
    apply inverse_of_energy hdual _ _ hnonneg
    intro W hW
    have hloc := sum_localised_pair_bound hcut hrest (by omega) hβ hh hhr
      (show (0 : ℝ) ≤ 25 by norm_num) X η Y hY χ hχ₁ hχ₂ hχ₃ hχ₄
      F (fun i => Measurable.of_eval fun I' => (hF i I').measurable)
      (fun i => box_class (by omega) β X η _ (hF i) (hfibre i X η))
      (fun i ξ => box_class (by omega) β (Y i) ξ _ (hF i) (hfibre i (Y i) ξ))
      (sum_class (by omega) β X η F hF (fun i => hfibre i X η))
      hFχ g hg hgi
      (fun i ξ U _ hU hUf hfin => by
        have ht := (P i).local_dual hRot hC (by omega) hβ A A' hA' hL (hℓ i)
          (hcard i) (hne i) ξ U (fun q I' hi => hU q I' (by simpa [χ,hℓ i,labels] using hi)) hUf
        simpa only [hX i,hℓ i,Nat.cast_pow] using ht (by simpa [hℓ i,h] using hfin)) W hW
    have he : (2*(25 : ℝ)+4*(0+1 : ℕ)*h^2*(8/h)^2) = 306 := by
      push_cast
      field_simp
      ring
    simpa only [he] using hloc
  calc
    _ ≤ ∫ η, 306 * ∑ i, ∫ q, g i (glue X q η) ∂condLaw β X η ∂μ :=
      integral_mono_ae hi ((integrable_finsetSum _ (fun i _ => (hfub i).2.1)).const_mul _) hpoint
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hfub i).2.1)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hfub i).2.2

end SigmaModel.ScreenPairScore

