module

public import SigmaModel.Proofs.Moves.ObservationSelectors.SpinMatch
public import SigmaModel.Proofs.Moves.ObservationSelectors.SpinSymmetry
public import SigmaModel.Proofs.Moves.ObservationSelectors.SizeBounds
public import SigmaModel.Proofs.Moves.LocalIncrement.LocalIncrement

/-!
# Observation selector assembly at a fixed local model
P2:L1586–1754, L1769.

The scale and size bounds are fixed before the coupling and the volumes.
The two grids use the same coefficient bounds and matched retractions.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

open SpinParameters

/-- The noise candidates at one block size, including their two exact comparison laws. -/
structure NoiseKit (n L : ℕ) (φ : ℝ → ℝ) (d : Tests) (B m c : ℝ) where
  rule : (g : Grid) → g.Y → MoveRule g.X g.Y g.Y g.index id n
  onGrid : ∀ g : Grid, g.Legal → g.L = L → ∀ Y : g.Y,
    (rule g Y).IsCandidate B Y 0 0 ∧ (rule g Y).PathMaps B ∧
      (∀ mark, (rule g Y).kind mark = .noise) ∧
      (∀ mark t r, ((rule g Y).path mark t r).1 = r.1) ∧
      g.NoiseMoves φ d (rule g Y) c true ∧
      (∀ U : Config g.X n → ℝ, (rule g Y).Descends (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} c ∧
        ∀ b, 1 ≤ b →
        (rule g Y).PathDescent (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} b B c) ∧
      ∀ r ∈ g.running φ d, 2 * d.δ ≤ g.noiseChord φ r.1 r.2 Y → m ≤ (rule g Y).mass r
  patchMatch : ∀ g g' : Grid, g.Legal → g'.Legal → g.L = L → g'.L = L →
    ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s)
      (P : RulePatchMap g.index id g'.index id m), P.GridOffsets →
    ∀ Y : neighbourhood A s, P.rulesAgree (rule g Y.val) (rule g' (m.equiv Y).val) true
  symmetric : ∀ g : Grid, g.Legal → g.L = L → g.remainder = 0 →
    ∀ (σ : g.Y ≃ g.Y) (f : g.X ≃ g.X), g.Symmetry σ f →
    ∀ Y : g.Y, RuleCarried σ f σ true (rule g Y) (rule g (σ Y))

/-- The regular flow tests and one matching noise bank supply the observation-stage selectors. -/
theorem assemble_stage {n L : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (d : Tests) (hd : d.Valid) (hsmall : (8 * d.T) ^ (1 / Compact.p) < d.τ / 32)
    {C c cstar Cstar csp agr : ℝ} (hC : 0 < C) (hc : 0 < c) (ha : 0 < agr)
    (P : SpinParameters) (hP : P.Valid)
    (hflow : ∀ (R : ℕ) [NeZero R], 100 * (P.k + 1) ≤ R →
      ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy d.τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      ∀ b, P.minStrength ≤ b → P.TestsOn d U b)
    (hmean : ∀ g : Grid, g.Legal → g.L = L → ∀ q ∈ chart (n := n) (R := g.fine) d.τ,
      ∀ Y, 3 / 4 < ‖g.mean φ q Y‖)
    (hfine : CompactFineMatch.Stmt)
    {Bn mn cn : ℝ} (hBn : 1 ≤ Bn) (hmn : 0 < mn) (hcn : 0 < cn)
    (N : NoiseKit n L φ d Bn mn cn)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (s₀ k₀ : ℕ) :
    ∃ (c₀ cpath cnoise : ℝ) (kf : ℕ), 0 < c₀ ∧ 0 < cpath ∧ 0 < cnoise ∧
    ∀ Dsw : ℕ, ∃ (B mmin b₀ : ℝ) (k : ℕ), 1 ≤ B ∧ 0 < mmin ∧ 1 ≤ b₀ ∧ 0 < k ∧
    ∀ b : ℝ, b₀ ≤ b → let D := ⌈B * (1 + Real.log b)⌉₊
    ∀ Cpass : ℝ, ∀ ref : ObservationMoveInput n,
      ref.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      ref.g.remainder = 0 → ReferenceSymmetry d.τ ref.I.U →
    ∃ selRef : ref.Rules,
      ref.Selectors φ d cτ cm b B c₀ cpath cnoise mmin k k₀ kf D Dsw true selRef ∧
      ref.SelectorsMatch ref φ d cτ cm b D true true selRef selRef ∧
      ref.SelectorsSymmetric φ d cτ cm b true selRef ∧
    ∀ a : ObservationMoveInput n,
      a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      a.g.fine ≤ ref.g.fine → IncrementMatch false d.τ C agr s₀ a.I.U ref.I.U →
    ∃ sel : a.Rules,
      a.Selectors φ d cτ cm b B c₀ cpath cnoise mmin k k₀ kf D Dsw true sel ∧
      a.SelectorsMatch a φ d cτ cm b D true true sel sel ∧
      a.SelectorsMatch ref φ d cτ cm b D true false sel selRef := by
  classical
  obtain ⟨κ, hκ, hinc⟩ := CompactLocalIncrement.proof
  obtain ⟨M⟩ := meanTransport_nonempty hn
  obtain ⟨o⟩ : Nonempty (Sph n) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  let c₀ := min (P.pathDrop / 2) cn
  let cpath := min P.pathDrop cn
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hτ₁ : d.τ < 1 := hd.2.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hrate : 0 ≤ d.rate := hd.2.2.2.2.2.2.2.2.1.le
  have hδ : 0 ≤ d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le
  refine ⟨c₀, cpath, cn, P.k, lt_min (half_pos hP.drop_pos) hcn, lt_min hP.drop_pos hcn, hcn, ?_⟩
  intro Dsw
  let Tmax := max P.ordinaryTime P.highTime
  have htm : 0 ≤ Tmax := hP.ordinaryTime_pos.le.trans (le_max_left _ _)
  let Nspin : ℕ := (2 * P.k + 1) ^ 2
  obtain ⟨Bm, hBm, hmaps⟩ := flowCandidate_regular M hn Nspin htm
  obtain ⟨A, hAw, hAe, hAd, hAm, hNear⟩ := exists_nearby_bounds hn hP d hd hC hc ha
  obtain ⟨w₀, b₀, hw₀, hb₀, hScale⟩ := exists_scale P hP d hτ A hAw hAe hAd κ s₀ Dsw ha
  obtain ⟨J₉, hJ₉, hJet⟩ := exists_nine_bound hP d κ s₀ Dsw hn ha hw₀
  let ρ := 2 * k₀ + Dsw + 2 * P.k
  let ρmove := ρ + 2 * P.k
  let k := 2 * k₀ + ρmove + 1
  let over : ℕ := (4 * (L + 1) ^ 2 + 6) * (4 * k + 1) ^ 2
  let card : ℕ := (2 * (L + 1) ^ 2 + 1) * (2 * (2 * k₀ + ρ) + 1) ^ 2
  let extra : ℕ := ρmove + 4 * (d.rcut + 1) + 4 * k₀ + 1
  let G : ℝ := 3 * P.readCoefficient d κ s₀ Dsw agr + extra
  have hG : 0 ≤ G := by
    have := readCoefficient_nonneg (P := P) d κ s₀ Dsw ha
    dsimp [G]
    positivity
  have hOver : 0 ≤ (over : ℝ) := Nat.cast_nonneg _
  let B := 1 + Bn + Bm + P.pathRise + J₉ + 63 + over + G
  have hBig : 1 ≤ B ∧ Bn ≤ B ∧ Bm ≤ B ∧ P.pathRise ≤ B ∧ J₉ ≤ B ∧ 63 ≤ B ∧
      (over : ℝ) ≤ B ∧ G ≤ B := by dsimp [B]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [hP.rise_pos]
  let mass := min P.directionMass mn
  let mmin := mass / (card : ℝ)
  have hmass : 0 < mass := lt_min hP.mass_pos hmn
  have hcard : 0 < (card : ℝ) := by dsimp [card]; positivity
  have hmmin : 0 < mmin := div_pos hmass hcard
  refine ⟨B, mmin, b₀, k, hBig.1, hmmin, hb₀, by dsimp [k]; omega, ?_⟩
  intro b hb D Cpass ref href h0 hrefsym
  let s := depth s₀ agr b
  let r := P.margin κ s
  let step := Real.exp (-agr * s / 3)
  let ε := w₀ / b ^ 5 / 2
  let read := r + P.extraRead d Dsw
  let ρread := ρmove + 2 * read + 4 * (d.rcut + 1) + 2 * k₀
  let p : Bounds := ⟨b, B, c₀, cpath, cn, mmin, k, k₀, P.k, D, Dsw⟩
  have hS := hScale b hb
  have hε : 0 < ε := by dsimp [ε]; positivity [zero_lt_one.trans_le hS.strength]
  have hε1 : ε ≤ 1 / 2 := by dsimp [ε]; linarith [hS.w_le_one]
  have hspos : 0 < step := Real.exp_pos _
  have hstep : |step| ≤ d.τ / 64 := by rw [abs_of_pos hspos]; exact hS.small_step.le
  have hsr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hκ.ne' (by omega))
  have hD := readEnlargement_le (P := P) d κ s₀ Dsw ha hS.strength extra 3 hBig.2.2.2.2.2.2.2
  change 3 * read + extra ≤ D at hD
  have hreadBig : 2 * k₀ + ρread ≤ D := by dsimp [ρread, extra] at *; omega
  have hρ : ρ ≤ D := by dsimp [ρread, ρmove] at hreadBig; omega
  have hρmove : ρmove ≤ D := by dsimp [ρread] at hreadBig; omega
  have hρread : ρread ≤ D := by omega
  have hRad : P.k ≤ read := by unfold read extraRead; omega
  have hrD : r ≤ D := by unfold read at hD; omega
  have hkD : P.k ≤ D := by omega
  have hDepth : s₀ ≤ s := Nat.le_add_right _ _
  have hmapsB : Bm ≤ B := hBig.2.2.1
  have hjetB : J₉ * b ^ (63 : ℝ) ≤ B * b ^ B :=
    mul_le_mul hBig.2.2.2.2.1 (Real.rpow_le_rpow_of_exponent_le hS.strength hBig.2.2.2.2.2.1)
      (Real.rpow_nonneg (by linarith [hS.strength]) _) (by linarith [hBig.1])
  let setup (a : ObservationMoveInput n)
      (h : a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1)
      (Δ : Finset a.g.X → Config a.g.X n → Config a.g.X n → ℝ)
      (hΔ : LocalIncrement d.τ C agr s P.k r a.I.U Δ) :
      WeightSetup P d a.I.U Δ hn p step ε A.error r := by
    have hR := coarse_le_fine h.1
    have hside := h.2.2.1
    have hI := h.2.2.2.1
    have hf := hflow a.g.fine (by omega) a.I.U a.I.K hI.1 hI.2.1 hI.2.2.1 b hS.flow_strength
    refine ⟨by omega, hf, hP, hτ, hτ₁, hT, hrate, hS.strength, hstep, hε, hε1, hAm,
      le_rfl, min_le_left _ _, min_le_left _ _, hBig.2.2.2.1, ⟨C, agr, s, hΔ⟩, hsr, ?_⟩
    intro high y q v z hv
    refine hNear a.g.fine (by omega) a.I.U hI.1 Δ s r Dsw hsr hΔ b (w₀ / b ^ 5)
      (by positivity [zero_lt_one.trans_le hS.strength]) hS.small_w hS.energy
      hS.small_step hS.slope hS.curvature high y q v z ?_
    exact fun x hx => (hv x hx).trans_eq (by dsimp [ε]; ring)
  let bank (a : ObservationMoveInput n)
      (h : a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1)
      (Δ : Finset a.g.X → Config a.g.X n → Config a.g.X n → ℝ)
      (hΔ : LocalIncrement d.τ C agr s P.k r a.I.U Δ) :
      GridBank a.g n φ d a.I.U p read mass := by
    let S := setup a h Δ hΔ
    refine buildBank M φ o P d p step ε r Δ hn S hd hsmall (N.rule a.g) (min_le_left _ _)
      ?_ ?_ ?_ ?_ ?_
    · intro high y
      let W := P.weightData d b step r Dsw Δ high y
      have hA : W.supportSites.card ≤ Nspin :=
        (Finset.card_le_card (Replace.Compare.ball_mono (P.radius_le hP high))).trans
          (MovesMixture.card_ball_le _ _)
      have ht : 0 ≤ P.time high ∧ P.time high ≤ Tmax := by
        cases high
        · exact ⟨hP.ordinaryTime_pos.le, le_max_left _ _⟩
        · exact ⟨hP.highTime_pos.le, le_max_right _ _⟩
      have H := hmaps a.g φ hφ W.cutoff (P.cutoff_bounds high y) W.supportSites hA
        (P.cutoff_eq_zero hP high y) W.time ht.1 ht.2
        (fun a => W.weight hn ε o a.1.1 a.2) (a.g.index y)
        (W.supportSites.image a.g.index) (W.readSet.image a.g.index) (Finset.Subset.refl _)
      exact spinRule_candidate S hφ hBig.1 (hmean a.g h.1 h.2.1) high y
        ⟨H.1.mono (by linarith) hmapsB, pathMaps_flowCandidate_mono hmapsB H.2⟩
        (hJet b hS.strength hε1 a.g.fine Δ step high y o (rawSet_closed S o high y) _ Sum.inl)
        hjetB
    · intro Y
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := N.onGrid a.g h.1 h.2.1 Y
      exact noise_isCandidate hBn hBig.2.1 hS.strength (min_le_right _ _) (min_le_right _ _)
        h₁ h₂ h₃ h₄ h₅ a.I.U (h₆ a.I.U).1 ((h₆ a.I.U).2 b hS.strength)
    · intro Y
      obtain ⟨_, _, _, _, _, _, _, hm, _⟩ := (N.onGrid a.g h.1 h.2.1 Y).1
      simpa [ball, square] using hm
    · intro Y
      obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := (N.onGrid a.g h.1 h.2.1 Y).1
      simpa [ball, square] using hr
    · intro q hq Y hy
      obtain ⟨_, _, _, _, _, _, hMass⟩ := N.onGrid a.g h.1 h.2.1 Y
      exact (min_le_right _ _).trans (hMass q hq hy)
  have hAll : ∀ (a : ObservationMoveInput n)
      (h : a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1)
      (Δ : Finset a.g.X → Config a.g.X n → Config a.g.X n → ℝ)
      (hΔ : LocalIncrement d.τ C agr s P.k r a.I.U Δ),
    a.Selectors φ d cτ cm b B c₀ cpath cn mmin k k₀ P.k D Dsw true
      ((bank a h Δ hΔ).selectors cτ cm ρ ρmove ρread) := by
    intro a h Δ hΔ
    have hover' : (((4 * (a.g.L + 1) ^ 2 + 6) * (4 * k + 1) ^ 2 : ℕ) : ℝ) ≤ B := by
      rw [h.2.1]
      exact hBig.2.2.2.2.2.2.1
    have hm : mmin * ((2 * (a.g.L + 1) ^ 2 + 1) * (2 * (2 * k₀ + ρ) + 1) ^ 2 : ℕ) ≤ mass := by
      rw [h.2.1, show ((2 * (L + 1) ^ 2 + 1) * (2 * (2 * k₀ + ρ) + 1) ^ 2 : ℕ) = card from rfl]
      exact (div_mul_cancel₀ mass hcard.ne').le
    exact selectors_of_bank (bank a h Δ hΔ) h.1 hS.strength hBig.1 hT hδ hmmin.le
      (show 2 * k₀ + Dsw + 2 * P.k ≤ ρ from le_rfl)
      (show ρ + 2 * P.k ≤ ρmove from le_rfl)
      (show ρ + 2 * read ≤ ρread by dsimp [ρread, ρmove]; omega)
      (show 2 * k₀ + ρmove ≤ k by dsimp [k]; omega)
      (show ρmove + 4 * (d.rcut + 1) + 2 * k₀ ≤ ρread by dsimp [ρread]; omega)
      hreadBig hover' hm h.2.2.2.2.2.1
  obtain ⟨Δref, hdRef, hSym, hSelf, hact⟩ := hinc n hn C c agr d.τ hC hc ha hτ hτ₁ s₀ s P.k
    hDepth ref.g.fine (by
      change 100 * (r + 1) ≤ ref.g.fine
      have := coarse_le_fine href.1
      have := href.2.2.1
      omega) ref.I.U
    href.2.2.2.1.1 href.2.2.2.1.2.2.2.2 hrefsym
  let F := bank ref href Δref hdRef
  have hMatch : ∀ (a a' : ObservationMoveInput n)
      (h : a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1)
      (h' : a'.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1)
      (Δ : Finset a.g.X → Config a.g.X n → Config a.g.X n → ℝ)
      (Δ' : Finset a'.g.X → Config a'.g.X n → Config a'.g.X n → ℝ)
      (hΔ : LocalIncrement d.τ C agr s P.k r a.I.U Δ)
      (hΔ' : LocalIncrement d.τ C agr s P.k r a'.I.U Δ') (same : Bool),
      IncrementsAgree d.τ P.k r same Δ Δ' →
      (same = true → a.g.fine = a'.g.fine) → (same = false → a.g.fine ≤ a'.g.fine) →
      a.SelectorsMatch a' φ d cτ cm b D true same
        ((bank a h Δ hΔ).selectors cτ cm ρ ρmove ρread)
        ((bank a' h' Δ' hΔ').selectors cτ cm ρ ρmove ρread) := by
    intro a a' h h' Δ Δ' hΔ hΔ' same hm hsame hle
    refine (bank a h Δ hΔ).selectors_match (bank a' h' Δ' hΔ') hρ hρmove hρread same ?_ ?_
    · intro A A' t ht m hsame' Q hQ y hy high
      change 10 * (D + 1) ≤ t at ht
      exact SpinParameters.spinRule_marksAgree (M := M) (o := o)
        (setup a h Δ hΔ) (setup a' h' Δ' hΔ')
        hfine h.1 h'.1 (h.2.1.trans h'.2.1.symm) hφ h.2.2.1 h'.2.2.1 hsame' hsame hle
        Q hQ (show ρ + 4 * D ≤ t by omega) (show 3 * read ≤ D by omega) hm y hy high
    · intro A A' t m Q hQ Y
      exact N.patchMatch a.g a'.g h.1 h'.1 h.2.1 h'.2.1 A A' t m Q hQ Y
  refine ⟨F.selectors cτ cm ρ ρmove ρread, hAll ref href Δref hdRef,
    hMatch ref ref href href Δref Δref hdRef hdRef true hSelf (fun _ => rfl) (fun _ => le_rfl),
    ?_, ?_⟩
  · exact F.selectors_symmetric href.1 h0 ρ ρmove ρread
      (fun σ f h => spinRule_marksConj (M := M) (o := o)
        (setup ref href Δref hdRef) href.1 h0 hφ h hSym)
      (N.symmetric ref.g href.1 href.2.1 h0)
  · intro a h hRle hA
    have hR := coarse_le_fine h.1
    have hsA := h.2.2.1
    obtain ⟨Δ, hΔ, hself, hcross⟩ :=
      hact a.g.fine (by change 100 * (r + 1) ≤ a.g.fine; omega) hRle a.I.U h.2.2.2.1.1
      h.2.2.2.1.2.2.2.2 hA
    exact ⟨(bank a h Δ hΔ).selectors cτ cm ρ ρmove ρread, hAll a h Δ hΔ,
      hMatch a a h h Δ Δ hΔ hΔ true hself (fun _ => rfl) (fun _ => le_rfl),
      hMatch a ref h href Δ Δref hΔ hdRef false hcross (by simp) (fun _ => hRle)⟩

end
end SigmaModel.CompactObservationSelectors

