module

public import SigmaModel.Statements.Stiff.ScaledParts
public import SigmaModel.Proofs.Stiff.PoleCoreJets.Area
public import SigmaModel.Proofs.Stiff.PoleCoreJets.Chain
public import SigmaModel.Proofs.Stiff.PoleCoreJets.Smooth
public import SigmaModel.Proofs.Euclid.Recursion.JetWords

/-!
# `PoleCoreJets`
P2:L2708–2714. The part `poleCore` of the potential in the pole chart is the potential of
`RegularPotentialJets` at the constant field, composed with the pole chart at each coarse site,
minus the logarithms of the area of the truncated coordinates. Its mixed derivatives through order
eight are bounded at the pole of the coarse field and at every value of the fine coordinates.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.RegularJetEstimate
open SigmaModel.RegularFamily (coarseMap flatMap)
open SigmaModel.EuclidRecursion (jetDirection)
open Set Filter
open scoped Topology

namespace SigmaModel.PoleCoreJets

variable {g : Grid} {d : ℕ}

/-- The mixed derivatives in real coordinates of a function smooth near parameter zero. -/
private theorem euclidMixed_eq_iterated {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {U : Set (κ → ℝ)} {F : (κ → ℝ) → EuclidCoords ι d → ℝ} (hU : IsOpen U)
    (h0 : 0 ∈ U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ))
    (L : List (κ ⊕ EuclidCoord ι d)) (z : EuclidCoords ι d) :
    euclidMixed F L 0 z =
      iteratedFDeriv ℝ L.length (Function.uncurry F) (0, z)
        (fun i => jetDirection (L.get i)) := by
  have hp : ((0 : κ → ℝ), z) ∈ U ×ˢ (univ : Set (EuclidCoords ι d)) := ⟨h0, trivial⟩
  have hs := hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
  have h := EuclidRecursion.directionWord_ofFn_at L.length (fun i => jetDirection (L.get i))
    (Function.uncurry F) (0, z) (hs.of_le (by exact_mod_cast le_top))
  have e : List.ofFn (fun i => jetDirection (L.get i)) = L.map jetDirection := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  exact (EuclidRecursion.mixed_word hU hF L hp).trans
    ((congrArg (fun l => Bg.RotationWords.directionWord l (Function.uncurry F) (0, z))
      e.symm).trans h)

private theorem continuous_flatChart {Y : Type} [Fintype Y] :
    Continuous (fun θ : Y × Fin d → ℝ => flatMap Y (d+1) (chartField (coarseMap Y d θ))) := by
  have hc : Continuous (driftChart (d := d)) := by
    rw [show driftChart (d := d) = fun u =>
      Real.sqrt (1 - ‖u‖^2) • (poleSpin d : Amb (d+1)) + poleEmbed d u from funext driftChart_eq]
    exact ((continuous_const.sub (continuous_norm.pow 2)).sqrt.smul continuous_const).add
      (poleEmbed d).continuous
  refine (flatMap Y (d+1)).continuous.comp (continuous_pi fun y => ?_)
  exact hc.comp ((continuous_apply y).comp (coarseMap Y d).continuous)

/-- The loss of the labels of the blocks is at most the loss of the given labels. -/
private theorem cutLoss_mono {m n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hmn : m ≤ n)
    (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) (J : Fin n → g.X ⊕ g.Y)
    (h : ∀ i, ∃ j, I i = J j) : cutLoss τ z I ≤ cutLoss τ z J := by
  classical
  have h1 : (1 : ℝ) ≤ (τ^n)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hτ.le hτ1)
  unfold cutLoss
  by_cases hI : ∃ x, (∃ i, I i = .inl x) ∧ τ/32 ≤ ‖euclidSite z x‖
  · have hJ : ∃ x, (∃ i, J i = .inl x) ∧ τ/32 ≤ ‖euclidSite z x‖ := by
      obtain ⟨x, ⟨i, hi⟩, hx⟩ := hI
      obtain ⟨j, hj⟩ := h i
      exact ⟨x, ⟨j, hj.symm.trans hi⟩, hx⟩
    rw [ite_eq_left hI, ite_eq_left hJ]
    exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hτ.le hτ1 hmn)
  · rw [ite_eq_right hI]
    split_ifs
    exacts [h1, le_rfl]

private theorem one_le_cutLoss {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) : 1 ≤ cutLoss τ z I := by
  classical
  unfold cutLoss
  split_ifs
  exacts [(one_le_inv₀ (by positivity)).2 (pow_le_one₀ hτ.le hτ1), le_rfl]

private theorem one_le_siteWeight (rate : ℝ) (z : EuclidCoords g.X d) (Y : g.Y) :
    1 ≤ siteWeight rate z Y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

/-- The logarithms of the area contribute only to derivatives in the coordinates of one site. -/
private theorem area_term {trunc : PassProfile (1/32) (1/16)} {Γ τ b : ℝ} (hΓ : 0 ≤ Γ)
    (harea : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ n, 1 ≤ n → n ≤ 8 → ∀ a : Amb d,
      ‖iteratedFDeriv ℝ n (siteArea trunc τ) a‖ ≤ Γ * (if τ/32 ≤ ‖a‖ then (τ^n)⁻¹ else 1))
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hb : 1 ≤ b) (rate : ℝ) (z : EuclidCoords g.X d) {n : ℕ}
    (hn : 1 ≤ n) (hn8 : n ≤ 8) (w : Fin n → (g.Y × Fin d) ⊕ EuclidCoord g.X d)
    (J : Fin n → g.X ⊕ g.Y) (hJ : ∀ i, J i = coordLabel (w i)) (i₁ i₂ : Fin n) :
    |iteratedFDeriv ℝ n (fun p : (g.Y × Fin d → ℝ) × EuclidCoords g.X d =>
        areaSum trunc τ p.2 / (2*b)) (0, z) (fun i => jetDirection (w i))| ≤
      Γ * (cutLoss τ z J * siteWeight rate z (blockLabel g (J i₁)) *
        Real.exp (-rate * siteDist (blockLabel g (J i₁)) (blockLabel g (J i₂)))) := by
  classical
  have hcut := one_le_cutLoss hτ hτ1 z J
  have hsw := one_le_siteWeight rate z (blockLabel g (J i₁))
  have hR : 0 ≤ Γ * (cutLoss τ z J * siteWeight rate z (blockLabel g (J i₁)) *
      Real.exp (-rate * siteDist (blockLabel g (J i₁)) (blockLabel g (J i₂)))) :=
    mul_nonneg hΓ (mul_nonneg (mul_nonneg (zero_le_one.trans hcut) (zero_le_one.trans hsw))
      (Real.exp_nonneg _))
  set A : EuclidCoords g.X d → ℝ := fun z => (2*b)⁻¹ • areaSum trunc τ z with hA
  have hAs : ContDiff ℝ (⊤ : ℕ∞) A := (areaSum_contDiff trunc hτ hτ1).const_smul _
  have he : (fun p : (g.Y × Fin d → ℝ) × EuclidCoords g.X d => areaSum trunc τ p.2 / (2*b)) =
      A ∘ ContinuousLinearMap.snd ℝ (g.Y × Fin d → ℝ) (EuclidCoords g.X d) := by
    funext p
    simp [hA, div_eq_inv_mul]
  set S := ContinuousLinearMap.snd ℝ (g.Y × Fin d → ℝ) (EuclidCoords g.X d)
  rw [he, S.iteratedFDeriv_comp_right hAs (0, z) (i := n) (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change |iteratedFDeriv ℝ n A z (fun i => (jetDirection (w i)).2)| ≤ _
  by_cases hfine : ∀ i, ∃ c, w i = .inr c
  swap
  · push Not at hfine
    obtain ⟨i, hi⟩ := hfine
    have h0 : (jetDirection (w i)).2 = 0 := by
      cases h : w i with
      | inl a => rfl
      | inr c => exact (hi c h).elim
    rw [ContinuousMultilinearMap.map_coord_zero _ i h0, abs_zero]
    exact hR
  choose c hc using hfine
  have hdir : (fun i => (jetDirection (w i)).2) =
      fun i => (Pi.single (c i) 1 : EuclidCoords g.X d) := by
    funext i
    rw [hc i]
    rfl
  have hsmul : iteratedFDeriv ℝ n A z = (2*b)⁻¹ • iteratedFDeriv ℝ n (areaSum trunc τ) z :=
    iteratedFDeriv_const_smul_apply' ((areaSum_contDiff trunc hτ hτ1).of_le
      (by exact_mod_cast le_top)).contDiffAt
  rw [hdir, hsmul, _root_.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity)]
  have hb' : (2*b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine (mul_le_of_le_one_left (abs_nonneg _) hb').trans ?_
  by_cases hone : ∀ i, (c i).1 = (c i₁).1
  swap
  · push Not at hone
    obtain ⟨i, hi⟩ := hone
    rw [areaSum_iterated_mixed trunc hτ hτ1 z c i i₁ hi, abs_zero]
    exact hR
  set x := (c i₁).1 with hx
  have hlab (i : Fin n) : J i = .inl x := by
    rw [hJ, hc i]
    exact congrArg Sum.inl (hone i)
  have hdist : siteDist (blockLabel g (J i₁)) (blockLabel g (J i₂)) = 0 := by
    rw [hlab, hlab]
    simp [siteDist]
  have hloss : (if τ/32 ≤ ‖euclidSite z x‖ then (τ^n)⁻¹ else 1) ≤ cutLoss τ z J := by
    split_ifs with h
    · unfold cutLoss
      rw [ite_eq_left (⟨x, ⟨i₁, hlab i₁⟩, h⟩ :
        ∃ x, (∃ i, J i = .inl x) ∧ τ/32 ≤ ‖euclidSite z x‖)]
    · exact hcut
  refine (areaSum_iterated_site trunc hτ hτ1 z (by omega) c x hone).trans
    ((harea τ hτ hτ1 n hn hn8 _).trans (mul_le_mul_of_nonneg_left ?_ hΓ))
  rw [hdist, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
  exact hloss.trans (le_mul_of_one_le_right (zero_le_one.trans hcut) hsw)

end SigmaModel.PoleCoreJets

namespace SigmaModel

open PoleCoreJets

/-- P2:L2708–2714. Mixed derivatives through order eight of the part without the area terms,
from those of the regular potential. -/
theorem PoleCoreJets.proof_of (hJ : RegularPotentialJets.Stmt) : PoleCoreJets.Stmt := by
  intro d hd c B a hc hB ha trunc
  obtain ⟨rate, hr, hJ⟩ := hJ d hd c B a hc hB ha trunc
  refine ⟨rate, hr, fun csp hcsp => ?_⟩
  obtain ⟨L₀, hL₀, hJ⟩ := hJ csp hcsp
  refine ⟨L₀, hL₀, fun L hL h8 M hM => ?_⟩
  obtain ⟨C, τ₀, hC, hτ₀, hτ₀1, hJ⟩ := hJ L hL h8 M hM
  obtain ⟨Γ, hΓ, harea⟩ := siteArea_jets d trunc
  obtain ⟨K, hK, hchain⟩ := abs_iteratedFDeriv_comp_poleMap_le d
  refine ⟨K*C + Γ + 1, τ₀, by positivity, hτ₀, hτ₀1, ?_⟩
  intro g hg hleg D hφ htr hτ hττ₀ hbτ hP hQ M' p hM' hS F z
  have hτ1 : D.tests.τ < 1 := hττ₀.trans_lt hτ₀1
  have hb : 1 ≤ D.b :=
    ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hτ.le hτ1.le)).trans hbτ
  have hgL : 10 ≤ g.L := hg ▸ hL₀.trans hL
  -- the potential near the constant field
  set H : (g.Y → Amb (d+1)) × EuclidCoords g.X d → ℝ := fun p => normalizedExtension
    (fun V' => D.family (fun _ => poleSpin d) (poleFrame d g.X) none V' p.2) p.1 with hHdef
  obtain ⟨U, hUo, hU0, hH⟩ := potential_smooth_near D hP hφ hleg hgL hτ hτ1 hS.1
  set A : (g.Y × Fin d → ℝ) × EuclidCoords g.X d → ℝ :=
    fun p => areaSum D.trunc D.tests.τ p.2 / (2*D.b) with hAdef
  have hFA : Function.uncurry F = H ∘ poleMap - A := rfl
  set W : Set (g.Y × Fin d → ℝ) := {θ | ∀ y, ‖coarseMap g.Y d θ y‖ < 1} ∩
    (fun θ => flatMap g.Y (d+1) (chartField (coarseMap g.Y d θ))) ⁻¹' U with hWdef
  have hWo : IsOpen W := by
    refine IsOpen.inter ?_ (hUo.preimage continuous_flatChart)
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun y => isOpen_lt
      (((continuous_apply y).comp (coarseMap g.Y d).continuous).norm) continuous_const
  have hW0 : (0 : g.Y × Fin d → ℝ) ∈ W := by
    refine ⟨fun y => by rw [map_zero, Pi.zero_apply, norm_zero]; exact one_pos, ?_⟩
    change flatMap g.Y (d+1) (chartField (coarseMap g.Y d 0)) ∈ U
    rw [map_zero, chartField_zero]
    exact hU0
  have hAs : ContDiff ℝ (⊤ : ℕ∞) A :=
    ((areaSum_contDiff D.trunc hτ hτ1.le).comp contDiff_snd).div_const _
  have hsmooth (p : (g.Y × Fin d → ℝ) × EuclidCoords g.X d) (hp : p.1 ∈ W) :
      ContDiffAt ℝ (⊤ : ℕ∞) H (poleMap p) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (poleMap (Y := g.Y) (X := g.X) (d := d)) p := by
    have hopen : IsOpen ((flatMap g.Y (d+1) ⁻¹' U) ×ˢ (univ : Set (EuclidCoords g.X d))) :=
      (hUo.preimage (flatMap g.Y (d+1)).continuous).prod isOpen_univ
    refine ⟨hH.contDiffAt (hopen.mem_nhds ⟨hp.2, trivial⟩), ?_⟩
    refine (contDiffAt_pi.mpr fun y => ?_).prodMk contDiffAt_snd
    set M : (g.Y × Fin d → ℝ) × EuclidCoords g.X d →L[ℝ] Amb d :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb d) y).comp
        ((coarseMap g.Y d).comp (ContinuousLinearMap.fst ℝ (g.Y × Fin d → ℝ)
          (EuclidCoords g.X d)))
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (driftChart (d := d)) (M p) := contDiffAt_driftChart (hp.1 y)
    exact h.comp p M.contDiff.contDiffAt
  have hFat (p : (g.Y × Fin d → ℝ) × EuclidCoords g.X d) (hp : p.1 ∈ W) :
      ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) p := by
    rw [hFA]
    exact ((hsmooth p hp).1.comp p (hsmooth p hp).2).sub hAs.contDiffAt
  have hFW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (W ×ˢ univ) :=
    fun p hp => (hFat p hp.1).contDiffWithinAt
  refine ⟨hFat (0, z) hW0, ?_⟩
  intro J C' h1 h8' ls x₁ hx₁ x₂ hx₂
  set w : List ((g.Y × Fin d) ⊕ EuclidCoord g.X d) := J.map Sum.inl ++ C'.map Sum.inr with hw
  have hls : ls = w.map coordLabel := by
    simp only [ls, hw, List.map_append, List.map_map]
    rfl
  have hlen : ls.length = w.length := by rw [hls, List.length_map]
  have hwlen : w.length = J.length + C'.length := by simp [hw]
  have hn : 1 ≤ w.length := by omega
  have hn8 : w.length ≤ 8 := by omega
  have hget (i : Fin w.length) : ls.get (Fin.cast hlen.symm i) = coordLabel (w.get i) := by
    simp [List.get_eq_getElem, hls]
  have hmem (x : g.X ⊕ g.Y) (hx : x ∈ ls) : ∃ i : Fin w.length, coordLabel (w.get i) = x := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    exact ⟨Fin.cast hlen i, (hget _).symm.trans hi⟩
  obtain ⟨i₁, hi₁⟩ := hmem x₁ hx₁
  obtain ⟨i₂, hi₂⟩ := hmem x₂ hx₂
  set R : ℝ := cutLoss D.tests.τ z ls.get * siteWeight rate z (blockLabel g x₁) *
    Real.exp (-rate * siteDist (blockLabel g x₁) (blockLabel g x₂)) with hRdef
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg
    (zero_le_one.trans (one_le_cutLoss hτ hτ1.le z _))
    (zero_le_one.trans (one_le_siteWeight rate z _))) (Real.exp_nonneg _)
  have hmain : |iteratedFDeriv ℝ w.length (H ∘ poleMap) (0, z)
      (fun i => jetDirection (w.get i))| ≤ K * (C * R) := by
    refine hchain g.X g.Y H z w.length hn hn8 w.get (hsmooth (0, z) hW0).1 _
      (mul_nonneg hC.le hR) fun m hm hmn I hI hI' v hv => ?_
    obtain ⟨j₁, hj₁⟩ := hI' i₁
    obtain ⟨j₂, hj₂⟩ := hI' i₂
    have hj := hJ g hg hleg D hφ htr hτ hττ₀ hbτ hP hQ M' p hM' hS (fun _ => poleSpin d)
      (pole_mem_chart (by positivity)) (poleFrame d g.X) (isFrame_pole D hP) z m hm
      (hmn.trans hn8) I v (fun i => ⟨(norm_fst_le _).trans (hv i), (norm_snd_le _).trans (hv i)⟩)
      j₁
    have he : iteratedFDeriv ℝ m H (poleMap (0, z)) (fun j => fieldDir (I j) (v j)) =
        conditionalJet (D.family (fun _ => poleSpin d) (poleFrame d g.X) none)
          (fun _ => poleSpin d) z I v := by
      rw [poleMap_zero]
      refine congrArg _ (funext fun j => ?_)
      unfold fieldDir
      cases I j <;> rfl
    rw [he]
    refine hj.trans ?_
    have hloss : cutLoss D.tests.τ z I ≤ cutLoss D.tests.τ z ls.get :=
      cutLoss_mono hτ hτ1.le (hmn.trans hlen.ge) z I ls.get fun j => by
        obtain ⟨i, hi⟩ := hI j
        exact ⟨Fin.cast hlen.symm i, hi.trans (hget i).symm⟩
    have h1 : blockLabel g (I j₁) = blockLabel g x₁ := by rw [← hj₁, hi₁]
    have h2 : blockLabel g (I j₂) = blockLabel g x₂ := by rw [← hj₂, hi₂]
    have hdist : siteDist (blockLabel g x₁) (blockLabel g x₂) ≤ diameter (blockLabel g ∘ I) := by
      rw [← h1, ← h2]
      exact siteDist_le_diameter' (blockLabel g ∘ I) j₁ j₂
    have hexp : Real.exp (-rate * diameter (blockLabel g ∘ I)) ≤
        Real.exp (-rate * siteDist (blockLabel g x₁) (blockLabel g x₂)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hdist)
        (neg_nonpos.mpr hr.le))
    have hsw := zero_le_one.trans (one_le_siteWeight rate z (blockLabel g x₁))
    rw [h1, hRdef, mul_assoc C, mul_assoc C]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hloss hsw) hexp
      (Real.exp_nonneg _) ?_) hC.le
    exact mul_nonneg (zero_le_one.trans (one_le_cutLoss hτ hτ1.le z _)) hsw
  have harea' : |iteratedFDeriv ℝ w.length A (0, z) (fun i => jetDirection (w.get i))| ≤
      Γ * R := by
    have h := area_term hΓ harea hτ hτ1.le hb rate z hn hn8 w.get
      (fun i => ls.get (Fin.cast hlen.symm i)) hget i₁ i₂
    rw [hget, hget, hi₁, hi₂] at h
    rw [← htr] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hΓ)
    have hsw := zero_le_one.trans (one_le_siteWeight rate z (blockLabel g x₁))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hsw) (Real.exp_nonneg _)
    refine cutLoss_mono hτ hτ1.le hlen.ge z _ ls.get fun i => ⟨_, rfl⟩
  have hjet : euclidJet F J C' 0 z =
      iteratedFDeriv ℝ w.length (H ∘ poleMap) (0, z) (fun i => jetDirection (w.get i)) -
        iteratedFDeriv ℝ w.length A (0, z) (fun i => jetDirection (w.get i)) := by
    refine (euclidMixed_eq_iterated hWo hW0 hFW w z).trans ?_
    have h1 : ContDiffAt ℝ (w.length : ℕ∞) (H ∘ poleMap) (0, z) :=
      ((hsmooth (0, z) hW0).1.comp (0, z) (hsmooth (0, z) hW0).2).of_le
        (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ (w.length : ℕ∞) A (0, z) :=
      hAs.contDiffAt.of_le (by exact_mod_cast le_top)
    rw [hFA, iteratedFDeriv_sub_apply h1 h2, _root_.sub_apply]
  have htotal : |euclidJet F J C' 0 z| ≤ (K*C + Γ + 1) * R := by
    rw [hjet]
    refine (abs_sub _ _).trans ((add_le_add hmain harea').trans ?_)
    rw [add_mul, add_mul, one_mul, mul_assoc]
    linarith
  rw [hRdef] at htotal
  simpa only [mul_assoc] using htotal

end SigmaModel
