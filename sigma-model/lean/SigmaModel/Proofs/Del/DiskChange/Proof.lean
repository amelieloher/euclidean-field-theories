module

public import SigmaModel.Proofs.Del.DiskChange.ShallowLevel
public import SigmaModel.Defs.Spins

/-!
# Assembly of p.del.disk
`DelDiskChange` from the named statements. P2:L4380-4395, L4517-4533.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

/-- The branch i < k of `DelDiskAt`. -/
def DiskShallowAt {L : ℕ} (r : Rules 3 L) (b₁ k : ℕ) (u c η C H β : ℝ) (R : ℕ) : Prop :=
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin ((r.schedule H β R).J+1), i.val < k →
      let U := Ucost D r.φ r.t r.Kvel u c K f
      let flow := ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
        (fun l => i.val-k ≤ l.val ∧ l.val < i.val), ENNReal.ofReal (U l)
      Qcost D r.t b₁ K f i ≤ ENNReal.ofReal (C * Real.exp (η*D.b i.val)) *
        (flow + ENNReal.ofReal (Ecost hs f))

theorem micro_energy {R : ℕ} [NeZero R] {β : ℝ} [IsProbabilityMeasure (torusLaw β R R 3)]
    {f : Spins R 3 → ℂ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) :
    ∑ x, ENNReal.ofReal (∫ q, complexSiteSq f q x ∂torusLaw β R R 3) =
      ENNReal.ofReal (microscopicEnergy β f) := by
  have hint : ∀ x, Integrable (fun q => complexSiteSq f q x) (torusLaw β R R 3) := fun x => by
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((siteSq_continuous hf x).continuousOn (s := Set.univ))
    exact Integrable.of_bound (siteSq_continuous hf x).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun q => hM q (Set.mem_univ q))
  unfold microscopicEnergy
  rw [integral_finsetSum _ fun x _ => hint x,ENNReal.ofReal_sum_of_nonneg]
  exact fun x _ => integral_nonneg fun q => siteSq_nonneg f q x

theorem disk_shallow (hF : DelChildFaces.Stmt) (hL : DelRefinedLaws.Stmt)
    (hN : HistoryNormalisation.Stmt) (hI : DelInitialRecovery.Stmt) (hJ : JoinLattice.Stmt)
    (hE : DelMicroscopicPathEnvelope.Stmt) (hB : DelMicroscopicBalls.Stmt)
    (hC : DelCombinedCost.Stmt) (hT : DelLevelTests.Stmt) (hS : CompactScheduleLegal.Stmt) :
    ∀ (L : ℕ) (r : Rules 3 L), r.Valid →
    ∀ b₁ : ℕ, r.moveRadius ≤ b₁ →
    ∀ (a : ℝ), 0 < a →
    ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧
    ∀ (u c : ℝ), 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ η : ℝ, 0 < η → η < 1/10 → ∀ k : ℕ, 1 ≤ k →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    DiskShallowAt r b₁ k u c η C H β R := by
  intro L r hr b₁ hb₁ a ha
  have hr' := hr
  obtain ⟨-,hL10,hLd,-,ht,-,-,-,-,hα,-,-,-,-,-,-,hC1,-,-,-,-,-,-,-,-,-,hCm,hcD,hcP,-,-,-,-,-,-,-,
    -,-,-,-,hτz,-⟩ := hr'
  have hL0 : 0 < L := by omega
  obtain ⟨uM,cM,C₀,t₀,huM,hcM,hC₀,ht₀,hL⟩ := hL L r hr b₁ hb₁ a ha
  refine ⟨min uM (r.α/16),cM,lt_min huM (by linarith),hcM,?_⟩
  intro u c hu hu' hc hc' η hη hη1 k hk
  obtain ⟨Cr,hCr,hL⟩ := hL u c hu (hu'.trans (min_le_left _ _)) hc hc' η hη hη1
  obtain ⟨Cl,Hl,hCl,hHl,hL⟩ := hL Cr le_rfl 1 one_pos k hk
  obtain ⟨v,hv,hv1,hM⟩ := micro_pair hN hI hJ hE hB r.t ht (reserved hr) r.Cmove r.Pmove
    r.cDrop r.cPath hCm hcD hcP
  let radius := max b₁ ((Finset.range k).sup fun i =>
    shallowRadius L η Cr C₀ r.τzero t₀ b₁ i)
  obtain ⟨Bm,bm,Rm,hBm,hbm,hM⟩ := hM (η/1000) (by positivity) radius
  obtain ⟨Cb,Hb,hCb,hHb,hbias⟩ := bias_sum hC r hr u c hu (hu'.trans (min_le_right _ _)) hc
  obtain ⟨Ht,hHt,hT⟩ := hT L r hr
  obtain ⟨G,hG0,hstr⟩ := strength_step r hr
  obtain ⟨Hs,hHs,hS⟩ := hS 3 L le_rfl (le_trans (by norm_num) hL10) hLd a (r.C₁+2) r.t.mesh
    (Rm+1) ha (by linarith) ht.2.2.2.2.2.2.2.2.2.2.2.2.1
  let N₁ : ℝ := (4/v)^2
  have hN₁ : 0 < N₁ := by simp only [N₁]; positivity
  let A := max Cl 1
  have hA : 0 < A := lt_max_of_lt_right one_pos
  refine ⟨A*A*Bm*N₁*(1+1)+A*Cb,max bm (max Hl (max Hb (max Ht (max Hs (k*G))))),by positivity,
    hbm.trans (le_max_left _ _),?_⟩
  intro H hH
  simp only [ge_iff_le,max_le_iff] at hH
  obtain ⟨H1,H2,H3,H4,H5,H6⟩ := hH
  obtain ⟨βl,hβl,hL⟩ := hL H H2
  obtain ⟨βs,hβs,hS⟩ := hS H H5
  refine ⟨max βl βs,hβl.trans (le_max_left _ _),?_⟩
  intro β R hβ hR hs D hD hDT K hK f hf1 hf2 i hki
  simp only [max_le_iff] at hβ
  obtain ⟨hβ2,hβ3⟩ := hβ
  obtain ⟨hs',hside,hleg⟩ := hS β hβ3 R hR
  let j : Fin ((r.schedule H β R).J+1) := ⟨i.val-k,by have := i.isLt; omega⟩
  obtain hj0 : j = 0 := Fin.ext (by simp [j]; omega)
  let _ : NeZero ((r.schedule H β R).sideAt false 0) := (r.schedule H β R).levelNeZero hs false 0
  let _ := (r.schedule H β R).levelNeZero hs false 0
  let _ : LinearOrder (InitialLabel ((r.schedule H β R).sideAt false 0)) :=
    (D.initial false).order
  let _ : LinearOrder (InitialLabel ((r.schedule H β R).sideAt false
      ((0 : Fin ((r.schedule H β R).J+1)) : ℕ))) := (D.initial false).order
  have h3 : 3 ≤ (r.schedule H β R).sideAt false 0 :=
    hs.2.2.2.2.2.2.2.2.1 false _ (Nat.zero_le _)
  have hRm : Rm ≤ (r.schedule H β R).sideAt false 0 := by
    exact (Nat.le_succ Rm).trans (hside false 0 (Nat.zero_le _))
  have hguard := (hD.2.2.2.2.1 false 0).1
  have hH1 : 1 ≤ H := hs.2.2.2.2.1
  have hbi : H ≤ D.b i.val := hD.2.2.2.1.2.2.1 _ (by have := i.isLt; omega)
  have hbj : H ≤ D.b (0 : ℕ) := hD.2.2.2.1.2.2.1 _ (Nat.zero_le _)
  have hb0 : D.b 0 = β := hD.2.2.2.1.1.2.1
  have hstr' := hstr H β R hs D hD k i.val (by have := i.isLt; omega)
  rw [show i.val-k = 0 by omega] at hstr'
  have hbij : D.b (0:ℕ) ≤ 2*D.b i.val := by linarith
  obtain ⟨hRP,hRS,hIS,hdb,hZ⟩ := (hD.1 false).2.1
  have hprob : IsProbabilityMeasure (torusLaw (D.initial false).data.b
      ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0) 3) :=
    isProbabilityMeasure_torusLaw (by norm_num) _ _ _
  -- the law at level zero
  have hom : ∀ E, levelOmission (D.laws false) r.t D.b 0 E =
      omittedLaw r.t (D.initial false).data.b (initialEnergy (D.initial false).data.b
        fun q => (D.initial false).data.Z ∅ (spinState q)) E := by
    intro E
    have h1 : levelOmission (D.laws false) r.t D.b 0 E =
        omittedLaw r.t (D.b (0:ℕ)) ((D.laws false).U 0) E := by
      unfold levelOmission
      split
      · next h => rw [h]; exact (omitted_empty hguard _ _).symm
      · rfl
    rw [h1,hdb]
    have h2 : D.b (0:ℕ) = (r.schedule H β R).β := hb0
    rw [h2]
    refine omitted_congr r.t _ (fun q hq => ?_) E
    rw [((hD.1 false).1.2.1 q hq).2,hZ]
  have hlaw : (D.laws false).LevelLaw r.t D.b 0 =
      levelOmission (D.laws false) r.t D.b 0 ∅ := by
    unfold levelOmission; rw [ite_eq_left rfl]
  have hF0 : ∀ q ∈ chart r.t.τ, projected K f 0 q =
      initialTest (D.initial false).data f q := by
    intro q hq
    have h8 := hK.2.2.2.2.1 q hq
    refine Eq.trans ?_ (reverse_initial hN h3 (D.initial false).data hCm hcD hcP hRP hRS hIS
      hf1 hf2 q)
    change ((∫ x, (f x).re ∂K.initial q : ℝ) : ℂ)+
      Complex.I*((∫ x, (f x).im ∂K.initial q : ℝ) : ℂ) = _
    rw [h8]
    rfl
  let W : (r.schedule H β R).LevelSite false 0 → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (∫ q, complexSiteSq f q x ∂torusLaw (D.initial false).data.b
      ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0) 3)
  have hW : ∑ x, W x = ENNReal.ofReal (Ecost hs f) := by
    have h := micro_energy (R := (r.schedule H β R).sideAt false 0)
      (β := (D.initial false).data.b) hf2
    rw [hdb] at h
    simp only [W,hdb]
    exact h
  have micro : ∀ (o : (r.schedule H β R).LevelSite false 0)
      (ν : Measure (Config ((r.schedule H β R).LevelSite false 0) 3 ×
        Config ((r.schedule H β R).LevelSite false 0) 3)) (E E' : Finset _),
      (∀ᵐ z ∂ν, agreesOff (Compact.ball o radius) z.1 z.2) →
      ν.map Prod.fst ≤ levelOmission (D.laws false) r.t D.b 0 E →
      ν.map Prod.snd ≤ levelOmission (D.laws false) r.t D.b 0 E' →
      pairCost (projected K f 0) ν ≤ ENNReal.ofReal
          (Bm*Real.exp (7*(η/1000)*D.b (0:ℕ))) *
        ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist o x))*W x := by
    intro o ν E E' h1 h2 h4
    rw [hom] at h2 h4
    refine (pairCost_congr hF0 h2 h4).trans_le ?_
    have h5 := hM _ h3 hRm hguard (D.initial false).data
      (by rw [hdb]; exact H1.trans (hbj.trans hb0.le)) hRP hRS hIS hprob o ν E E' h1 h2 h4 f hf1 hf2
    rw [show D.b (0:ℕ) = (D.initial false).data.b from hb0.trans hdb.symm]
    exact h5
  have hbias' : ∀ l : Fin (r.schedule H β R).J, i.val-k ≤ l.val → l.val < i.val →
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      ∑ o, reverseBias D u c K f l o ≤
        ENNReal.ofReal Cb * ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l) := by
    intro l _ _
    obtain ⟨g1,-,g3,g4⟩ := hT H β R H4 hs D hD hDT K hK f hf1 hf2 l.castSucc
    exact hbias H β R hs H3 D hD hDT K f l g1 g3 g4
  have hnum := deep_numbers (A₁ := A) (B₁ := Bm) (Cb := Cb) (G₁ := 1) (N₁ := N₁) (η := η)
    (bi := D.b i.val) (bj := D.b (0:ℕ)) (P := Ecost hs f) (X := ENNReal.ofReal (Ecost hs f))
    (J := 0) (F := ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
      (fun l => i.val-k ≤ l.val ∧ l.val < i.val),
        ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l))
    hA hBm hCb one_pos hN₁ hη (by linarith) hbij (by rw [one_mul])
  simp only [add_zero] at hnum
  refine le_trans ?_ hnum
  have hA1 : 0 < A*Real.exp (η*D.b i.val/16) := by positivity
  have hAone : (1:ℝ≥0∞) ≤ ENNReal.ofReal (A*Real.exp (η*D.b i.val/16)) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ Real.exp (η*D.b i.val/16) := Real.one_le_exp (by
      have : 0 ≤ D.b i.val := by linarith
      positivity)
    nlinarith [le_max_right Cl 1]
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · -- no refinement at the lowest level
    obtain rfl : i = 0 := Fin.ext hi
    have h1 : Qcost D r.t b₁ K f 0 ≤ ENNReal.ofReal (Bm*Real.exp (7*(η/1000)*D.b (0:ℕ))) *
        (ENNReal.ofReal N₁ * ENNReal.ofReal (Ecost hs f)) := by
      unfold Qcost diskCost
      rw [← hW]
      refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((Finset.mul_sum _ _ _).ge.trans
        (mul_le_mul_right (weight_overlap (fun y => y) Function.injective_id hv hv1 W) _))
      unfold diskCostAt
      refine iSup₂_le fun pair hp => ?_
      obtain ⟨h2,E,E',h4,h5⟩ := hp
      refine micro y pair E E' ?_ h4 h5
      filter_upwards [h2] with z hz x hx
      refine hz x fun hx' => hx ?_
      have h6 := DelPairedReverse.nbhd_ball (A := {y}) (o := y) (r := 0) (s := b₁)
        (by rw [Finset.singleton_subset_iff]; exact mem_ball_of_dist (by
          unfold siteDist
          rw [sub_self,sub_self,ZMod.valMinAbs_zero]
          exact le_rfl)) hx'
      rw [Nat.zero_add] at h6
      exact DelPairedReverse.ball_mono (le_max_left _ _) h6
    refine h1.trans ?_
    calc _ ≤ ENNReal.ofReal (A*Real.exp (η*D.b (0:Fin ((r.schedule H β R).J+1)).val/16)) *
          (ENNReal.ofReal (A*Real.exp (η*D.b (0:Fin ((r.schedule H β R).J+1)).val/16)) *
          (ENNReal.ofReal (Bm*Real.exp (7*(η/1000)*D.b (0:ℕ))) *
            (ENNReal.ofReal N₁ * ENNReal.ofReal (Ecost hs f)))) :=
          (le_mul_of_one_le_left zero_le hAone).trans
            (le_mul_of_one_le_left zero_le hAone)
      _ ≤ _ := mul_le_mul_right le_self_add _
  · have hlaws := hL β R hβ2 hR hs D hD hDT K hK f hf1 hf2 i hi
    have h1 := shallow_level hF D (fun l => hleg false l) hL0 K f i hi k b₁ hki η C₀ Cr t₀ 1 u c
      (A*Real.exp (η*D.b i.val/16)) v
      (ENNReal.ofReal (Bm*Real.exp (7*(η/1000)*D.b (0:ℕ)))) radius hη hC₀ hτz ht₀ hA1 hv hv1
      ((Finset.le_sup (f := fun i => shallowRadius L η Cr C₀ r.τzero t₀ b₁ i)
        (Finset.mem_range.2 hki)).trans (le_max_right _ _))
      (ENNReal.ofReal Cb) 0 rfl W ?_ ?_ hbias'
    · refine h1.trans (le_of_eq ?_)
      rw [hW]
    · -- the constant of the laws increases to A
      intro y pair hp
      obtain ⟨o,Λ,g1,g2,g3,g4,g5,g6⟩ := hlaws y pair hp
      have hle : ENNReal.ofReal (Cl*Real.exp (η*D.b i.val/16)) ≤
          ENNReal.ofReal (A*Real.exp (η*D.b i.val/16)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le)
      have hj : (⟨i.val-k,by have := i.isLt; omega⟩ : Fin ((r.schedule H β R).J+1)) = 0 := hj0
      rw [hj] at g4 g5 g6
      refine ⟨o,Λ,g1,g2,g3,?_,?_,g6.trans (mul_le_mul_left hle _)⟩
      · exact g4.trans (Measure.le_iff.2 fun s _ => by
          rw [Measure.smul_apply,Measure.smul_apply]; exact mul_le_mul_left hle _)
      · exact g5.trans (Measure.le_iff.2 fun s _ => by
          rw [Measure.smul_apply,Measure.smul_apply]; exact mul_le_mul_left hle _)
    · intro o ν h2 h4 h5
      rw [hlaw] at h4 h5
      exact micro o ν ∅ ∅ h2 h4 h5

/-- P2:L4380-4395, L4517-4533. -/
theorem proof_of (hF : DelChildFaces.Stmt) (hL : DelRefinedLaws.Stmt)
    (hP : DelRefinedPaths.Stmt) (hE : DelBallPathEnvelope.Stmt) (hB : DelProductBalls.Stmt)
    (hN : HistoryNormalisation.Stmt) (hI : DelInitialRecovery.Stmt) (hJ : JoinLattice.Stmt)
    (hE' : DelMicroscopicPathEnvelope.Stmt) (hB' : DelMicroscopicBalls.Stmt)
    (hC : DelCombinedCost.Stmt) (hT : DelLevelTests.Stmt) (hS : CompactScheduleLegal.Stmt)
    (hG : CompactLawGuards.Stmt) (hA : GradAllOmissionGradients.Stmt) : DelDiskChange.Stmt := by
  intro L r hr b₁ _ hb₁ a ha
  obtain ⟨u₁,c₁,hu₁,hc₁,deep⟩ := disk_deep hF hL hP hE hB hC hT hS hG hA L r hr b₁ hb₁ a ha
  obtain ⟨u₂,c₂,hu₂,hc₂,shallow⟩ := disk_shallow hF hL hN hI hJ hE' hB' hC hT hS L r hr b₁ hb₁ a ha
  refine ⟨min u₁ u₂,min c₁ c₂,lt_min hu₁ hu₂,lt_min hc₁ hc₂,?_⟩
  intro u c hu hu' hc hc' ψ hψ frame hf
  refine ⟨min (c/10) (1/10),lt_min (by positivity) (by norm_num),le_rfl,?_⟩
  intro η hη hη'
  obtain ⟨Dmin,hDmin,deep⟩ := deep u c hu (hu'.trans (min_le_left _ _)) hc
    (hc'.trans (min_le_left _ _)) ψ hψ frame hf η hη hη'
  refine ⟨Dmin,hDmin,fun ratio hratio => ?_⟩
  obtain ⟨smin,hsmin,deep⟩ := deep ratio hratio
  refine ⟨smin,hsmin,fun scale hscale => ?_⟩
  obtain ⟨k,C₁,H₁,hk,hC₁,hH₁,deep⟩ := deep scale hscale
  obtain ⟨C₂,H₂,hC₂,hH₂,shallow⟩ := shallow u c hu (hu'.trans (min_le_right _ _)) hc
    (hc'.trans (min_le_right _ _)) η hη (hη'.trans_le (min_le_right _ _)) k hk
  refine ⟨k,max C₁ C₂,max H₁ H₂,hk,lt_max_of_lt_left hC₁,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨β₁,hβ₁,deep⟩ := deep H ((le_max_left _ _).trans hH)
  obtain ⟨β₂,hβ₂,shallow⟩ := shallow H ((le_max_right _ _).trans hH)
  refine ⟨max β₁ β₂,hβ₁.trans (le_max_left _ _),?_⟩
  intro β R hβ hR hs D hD hDT K hK f hf1 hf2 i
  have mono : ∀ C' : ℝ, C' ≤ max C₁ C₂ → ENNReal.ofReal (C'*Real.exp (η*D.b i.val)) ≤
      ENNReal.ofReal (max C₁ C₂*Real.exp (η*D.b i.val)) := fun C' h =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  by_cases hki : i.val < k
  · have h := shallow β R ((le_max_right _ _).trans hβ) hR hs D hD hDT K hK f hf1 hf2 i hki
    dsimp only at h ⊢
    rw [ite_eq_left hki]
    exact h.trans (mul_le_mul_left (mono _ (le_max_right _ _)) _)
  · have h := deep β R ((le_max_left _ _).trans hβ) hR hs D hD hDT K hK f hf1 hf2 i
      (not_lt.1 hki)
    dsimp only at h ⊢
    rw [ite_eq_right hki]
    exact h.trans (mul_le_mul_left (mono _ (le_max_left _ _)) _)

end SigmaModel.DelDiskChange
