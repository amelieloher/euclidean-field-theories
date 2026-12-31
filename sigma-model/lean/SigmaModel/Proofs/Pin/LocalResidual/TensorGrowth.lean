module

public import SigmaModel.Proofs.Pin.LocalResidual.LocalJet
public import SigmaModel.Proofs.Pin.LocalResidual.Inverse
public import SigmaModel.Proofs.Lift.FlatScore.ChartData
public import SigmaModel.Proofs.Lift.Growth.WordBounds

/-! Polynomial growth for the physical, cut tensor at L4563. -/

public section

open scoped Matrix Topology
namespace SigmaModel.PinLocalResidual

open Bg LiftFlatScore LiftUncutSmoothProof LiftOneProof

theorem tensorGrowth (hSource : PinSourceModerate.Stmt)
    (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) (hpoly : 0 < Bpoly)
    (hc : 0 < c) (hcC : c ≤ C) (J J' : ℕ) (Cjet : ℕ → ℝ) :
    ∃ K b₀ : ℝ, ∃ E : ℕ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      D.strength/2 ≤ D.nextStrength → D.nextStrength ≤ 2*D.strength →
      ∀ X i, LiftPatchPeriod D X i →
      ∀ S x y q V,
        |D.pinLocalTensor J' X i q V S x y| ≤ K*D.strength^E ∧
        ∀ a, |liftBasisDeriv a (fun r => D.pinLocalTensor J' X i r V S x y) q| ≤
          K*D.strength^E := by
  obtain ⟨K,bI,E,hK,hbI,hinv⟩ :=
    chartInverse_jets hSource n L hn hL φ A F σpoly Bpoly d c C hσ hpoly hc hcC J J' Cjet
  obtain ⟨B,hB,hpush⟩ := inputTensor_jets n
  obtain ⟨Ccut,hCcut,hcut⟩ := pairCutoff_jets
  obtain ⟨N,hN,hcount⟩ := receiving_patch_card L
  obtain ⟨T,hT,hchart⟩ := chart_threshold n
  obtain ⟨W,hW,hword⟩ := ambient_word_bound 1
  let P := (Fintype.card (RotPlane n):ℝ)
  let H := 1 + 4*(L:ℝ)^2*P
  let b₀ := max bI (max T (Real.exp (max 16 L)))
  let M := 2*(1+4*N*Ccut)*H^2*(B*K)
  refine ⟨(1+W)*M,b₀,E+212,by positivity,hbI.trans_le (le_max_left _ _),?_⟩
  intro D hb hJ hl hupper hspec hnext hnext' X i hperiod S x y q V
  have hbT : T ≤ D.strength := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hphys := hchart D.strength hbT
  have hbig := ((le_max_right T _).trans (le_max_right bI _)).trans hb
  have hp := (Real.exp_pos _).trans_le hbig
  have hlog := (Real.le_log_iff_exp_le hp).mpr hbig
  have hs : 16 ≤ Real.log D.strength := (le_max_left _ _).trans hlog
  have hsL : (L:ℝ) ≤ Real.log D.strength := (le_max_right _ _).trans hlog
  have hr : ChartReady D := ⟨hp,by linarith,hphys.2⟩
  have hscale : Real.log D.strength^45 ≤ Real.sqrt D.strength := by
    have hsmall := hr.scale_small
    have hsmall' : spinNoise D.strength*Real.log D.strength^60 ≤ 1 :=
      hsmall.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [spinNoise, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hp),mul_one] at hsmall'
    exact (pow_le_pow_right₀ hr.hs (by decide : 45 ≤ 60)).trans hsmall'
  have hgeom : LiftEdge.Patch D X i :=
    ⟨φ,hl.1,hperiod,by exact_mod_cast NeZero.pos L,hs,hnext,hscale⟩
  have hside : D.grid.side = L := by rw [hl.1]; rfl
  have hcount' := hcount X D.grid i (Real.log D.strength) hgeom.lawful hside hperiod.1 hr.hs
  have hcut' := hcut D X i N hN hr.hs hr.hb (by linarith) hnext' hcount'
    x.1 y.1 (Sum.elim q V)
  have hinv' := hinv D ((le_max_left ..).trans hb) hr hJ hl hupper hspec
  obtain ⟨G,hG,htrace⟩ := localTensor_germ D X i hgeom hr hsL J' q V x y S
    ((1+4*N*Ccut)*D.strength^51) K B E (by positivity) hK.le hB.le
    hcut' (fun W S Q h => hpush D hr J' W S Q K E hK.le h) hinv'
  have hlogb : Real.log D.strength ≤ D.strength := by linarith [Real.log_le_sub_one_of_pos hp]
  have hcard : (Fintype.card (LiftLabel (AuxCoarse D) n)+1:ℝ) ≤ H*D.strength^80 := by
    have h := blocks_card_bound L hr.hs
    have hh := h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hr.hs) hlogb 80) (by positivity : 0 ≤ 4*(L:ℝ)^2))
    simp only [LiftLabel,Fintype.card_prod,Nat.cast_mul]
    change _ * P + 1 ≤ _
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ P by positivity),
      one_le_pow₀ hr.hb (n := 80)]
  have hG' := hG.mono (show _ ≤ M*D.strength^(E+212) by
    calc
      _ ≤ 2*((1+4*N*Ccut)*D.strength^51) * ((H*D.strength^80)^2*
          (B*K*D.strength^(E+1))) := by gcongr
      _ = _ := by dsimp [M]; simp only [pow_add,pow_one]; ring)
  have hval := hG'.norm_le 0 (by decide)
  rw [norm_iteratedFDeriv_zero, htrace.self_of_nhds, Real.norm_eq_abs] at hval
  have hm : 0 ≤ M*D.strength^(E+212) := by positivity
  have hval' : |D.pinLocalTensor J' X i q V S x y| ≤ (1+W)*M*D.strength^(E+212) :=
    hval.trans (calc
      M*D.strength^(E+212) ≤ (1+W)*(M*D.strength^(E+212)) :=
        le_mul_of_one_le_left hm (by linarith)
      _ = _ := by ring)
  refine ⟨hval',fun a => ?_⟩
  · have hunit : LocWord.IsUnit [(a.1,planeGenerator a.2)] := by
      simpa [LocWord.IsUnit] using LiftGrowth.plane_unit a.2
    have h := hword q G _ _ htrace hG' [(a.1,planeGenerator a.2)] rfl hunit
    exact h.trans (by
      rw [add_mul,one_mul]
      have hm : 0 ≤ M*D.strength^(E+212) := by positivity
      nlinarith [hm])

end SigmaModel.PinLocalResidual
