module
public import SigmaModel.Statements.Screen.Decrease
public import SigmaModel.Proofs.Screen.Decrease.LargeBox
public import SigmaModel.Proofs.Screen.Decrease.Setup
public import SigmaModel.Proofs.Screen.Decrease.CommBounds
public import SigmaModel.Proofs.Screen.Decrease.ScoreBound
public import SigmaModel.Proofs.Screen.Decrease.Scales
public import SigmaModel.Proofs.Screen.Decrease.Profiles
public import SigmaModel.Proofs.Screen.Interior.Closed.ScreenInterior
public import SigmaModel.Proofs.Screen.Amplitude.Closed.ScreenAmplitude
public import SigmaModel.Proofs.Cluster.Profile.Cutoff

/-!
# ScreenDecrease
p.scr.decrease, L5991–L6079. The two commutator estimates are the open inputs
of L6034–L6049. The cutoff construction, spectral and wave estimates, and
exterior averaging are supplied by the accompanying files.
-/

public section
open MeasureTheory
open scoped ENNReal ENat InnerProductSpace
namespace SigmaModel
open FormCalc Bg ScreenDecrease ScreenInterior

private theorem plane_decrease
    (hComplex : FormComplexify.Stmt) (hTwo : ScreenCommTwoBound.Stmt)
    (hOne : ScreenCommOneBound.Stmt) :
    ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ),
      IsScreenScaleData n L J K β B →
      ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L^k) →
      ∀ (o : Site t w) (A : Fin n × Fin n), A ∈ planes n →
      let X := square o (L^k)
      let r := L^J
      let h := √((r : ℝ)*(L : ℝ)^k)
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r J β B X μ
      M < ⊤ →
      (∫ η, ‖boxPair β h X (rotArr (𝕜 := ℝ) (fun _ => 1)
        (fun _ => planeGen A.1 A.2)) η‖^2 ∂μ) ≤
        C*M.toReal*X.card/β/(1+Real.log ((L : ℝ)^k/r)) := by
  classical
  intro n L hn hL K hK
  obtain ⟨χ,hχ⟩ := ScreenCutoff.proof
  obtain ⟨Cp,hCp,hProf⟩ := ScreenProfile.proof χ hχ
  obtain ⟨C₀,hC₀,hInt⟩ := ScreenInterior.proof n L hn hL K hK
  obtain ⟨C₁,hC₁,hAmp⟩ := entry_pair_bound n L hn hL K hK
  obtain ⟨C₂,hC₂,hT⟩ := hTwo n L hn hL K χ hK hχ
  obtain ⟨C₃,hC₃,hW⟩ := hOne n L hn hL K χ hK hχ
  obtain ⟨Cf,hCf,hfilter⟩ := filter_scalar
  obtain ⟨D,hD,hDiscard⟩ := discarded_score_norm n Cp hCp.le
  obtain ⟨Z,hZ,hlarge⟩ := large_ratio
  let K₀ := 1+C₀+C₁+C₂+C₃
  let G := D^2*(K^3*2^8*(Nat.factorial 8 : ℝ))
  let Cbig := 2*(K₀^2+(1+√Cf+2*Cf+2*G)*(4*K₀+1))
  let C := 1+C₀*(1+Real.log (Z^4))+9*Cbig
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hk₀ : C₀ ≤ K₀ := by dsimp only [K₀]; linarith only [hC₁,hC₂,hC₃]
  have hk₁ : C₁ ≤ K₀ := by dsimp only [K₀]; linarith only [hC₀,hC₂,hC₃]
  have hk₂ : C₂ ≤ K₀ := by dsimp only [K₀]; linarith only [hC₀,hC₁,hC₃]
  have hk₃ : C₃ ≤ K₀ := by dsimp only [K₀]; linarith only [hC₀,hC₁,hC₂]
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hCbig : 0 < Cbig := by dsimp [Cbig]; positivity
  have hZlog : 0 ≤ Real.log (Z^4) := Real.log_nonneg (one_le_pow₀ hZ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro β B J hData t w k hk hb o A hA X r h μ _ hμ M hM
  have hrn : 0 < r := pow_pos (by omega : 0 < L) _
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hrn
  let S := (L : ℝ)^k
  have hS : (r : ℝ) ≤ S := by
    change (r : ℝ) ≤ (L : ℝ)^k
    rw [← Nat.cast_pow]
    exact_mod_cast Nat.le_of_dvd hb.1 (pow_dvd_pow L hk)
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hData.1
  let z := √(h/r)
  obtain ⟨hrh,hz,hhEq,hSEq⟩ := real_scale_geometry hr hS
  have hh : 1 ≤ h := hr.trans hrh
  let M₀ := M.toReal*X.card/β
  have hM₀ : 0 ≤ M₀ := div_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Nat.cast_nonneg X.card)) hβ.le
  let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => planeGen A.1 A.2)
  let m := ∫ η, ‖boxPair β h X U η‖^2 ∂μ
  have hm₀ : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have hInt' := hInt β B J hData t w k hk hb o A hA μ hμ hM
  obtain ⟨_,hm,hCut⟩ := hInt'
  let d := 1+Real.log (S/r)
  have hratio : 1 ≤ S/(r : ℝ) := (le_div_iff₀ (by linarith)).mpr (by rw [one_mul]; exact hS)
  have hd : 0 < d := by dsimp only [d]; linarith [Real.log_nonneg hratio]
  have heq : C*M.toReal*X.card/β/(1+Real.log ((L : ℝ)^k/r)) = C*M₀/d := by
    dsimp only [M₀,d,S]
    ring
  rw [heq]
  change m ≤ C*M₀/d
  by_cases hzZ : z < Z
  · have hdz : d ≤ 1+Real.log (Z^4) := by
      dsimp only [d]
      rw [hSEq, mul_div_cancel_left₀ _ (by exact_mod_cast hrn.ne' : (r : ℝ) ≠ 0)]
      exact add_le_add le_rfl (Real.log_le_log (pow_pos (by linarith only [hz]) 4)
        (pow_le_pow_left₀ (by linarith only [hz]) hzZ.le 4))
    apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ (C₀*M₀)*(1+Real.log (Z^4)) :=
        mul_le_mul hm hdz hd.le (mul_nonneg hC₀.le hM₀)
      _ = (C₀*(1+Real.log (Z^4)))*M₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hCbig,hC₀,hZlog]) hM₀
  have hzZ' := le_of_not_gt hzZ
  obtain ⟨hzu,haz,hdlog,haz',hz16,hze⟩ := hlarge z hzZ'
  let v := (r : ℝ)*z
  let u₀ := screenProfileInner r (1/100)
  let a := screenProfileLog u₀ v
  have hcomp := annulus_geometry hr hhEq hSEq hzu haz hdlog haz' hz16 hze
  obtain ⟨hu₀,hv₀,ha,hd',_,hv,hvh,hah,hstrip,hsh,hlh,hhs,hj,hjh⟩ := hcomp
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let F := screenProfile χ u₀ v
  let f := fun x y : Site t w => screenProfileAt F y x
  obtain ⟨_,_,_,_,hF,hFone,hFzero,_⟩ := hProf u₀ v hu₀ hv₀
  have hdiag (x : Site t w) : f x x = 1 :=
    profileAt_diag F (hFone 0 (by rw [norm_zero]; exact hu₀.le)) x
  have hsymm (x y : Site t w) : f x y = f y x :=
    profileAt_symm χ hχ u₀ v y x
  let T := (screenTiles X o r).filter fun D => ∀ y ∈ D, ∀ x ∉ X, 4*v+10 ≤ siteDist y x
  let P : Set (Site t w) := T.biUnion id
  have hP (x : X) (hx : x.val ∉ P) : boundaryLayer X h x = 0 :=
    layer_zero x ((bad_site_margin hb o hrn v x hx).trans hstrip)
  let W := fun q I => (commOneSource β X f A P q I : ℂ)
  let O := fun q I => (commOneSource β X f A Pᶜ q I : ℂ)
  have hβh : β ≤ K*h := by
    have hm : screenLog r 1 ≤ (r : ℝ) := by
      unfold screenLog
      rw [div_one,max_eq_right (Real.log_nonneg hr)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (r : ℝ) by linarith)]
    exact hData.2.1.trans ((mul_le_mul_of_nonneg_left hm hK.le).trans
      (mul_le_mul_of_nonneg_left hrh hK.le))
  have hM1 : 1 ≤ M.toReal := by
    have h := ENNReal.toReal_mono hM.ne (show (1 : ℝ≥0∞) ≤ M from le_sup_left)
    simpa only [ENNReal.toReal_one] using h
  have hQ (η : Config (Site t w) n) :
      ((4*(r : ℝ)^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ) *
        ‖boxCls β X O η‖)^2 ≤ G*M₀/a :=
    discarded_tail_sq hK hD hβ (Nat.cast_nonneg r) hh (by linarith only [hv]) hvh ha' hah hβh hj hjh
      (Nat.cast_nonneg X.card) hM1 (norm_nonneg _)
      (hDiscard β v hβ.le hv F hF hFzero X Pᶜ A hA η (by omega))
  have hT' := hT β B J hData t w k hk hb o A hA v hv₀ μ hμ hM
  have ht : (∫ η, screenBoxInverse β r X (commTwoSource X f A) η ∂μ) ≤ C₂*M₀*v^2/β := by
    simp_rw [commTwo_inverse_eq]
    exact hT'.trans_eq (by dsimp [M₀]; ring)
  have hW' := hW β B J hData t w k hk hb o A hA v hv₀ μ hμ hM
  have hw : (∫ η, screenBoxInverse β r X W η ∂μ) ≤ C₃*M₀/a := by
    have he := commOne_source_eq β X (T.biUnion id) f A
    change W = _ at he
    rw [he]
    exact hW'.trans_eq (by dsimp only [M₀,a]; ring)
  have hu : (∫ η, ‖boxPair β r X U η‖^2 ∂μ) ≤ C₁*M₀ :=
    (hAmp β B J hData t w k hk hb o A hA μ hμ hM).trans_eq (by dsimp [M₀]; ring)
  have hmBig : m ≤ Cbig*M₀/a := by
    have h := large_box_of_interior hComplex hn β r h v a S hβ hr hh
      (by linarith) ha' hsh hlh hhs X (square_exterior_nonempty hb o) f A hA hdiag hsymm
      P hP Cf M₀ G K₀ hCf hM₀ hG hK₀.le hfilter μ
      (fun V D₀ hV hD₀ => by
        obtain ⟨he,he₀,hb',hb₀⟩ := hCut V D₀ hV hD₀
        refine ⟨he,he₀.trans (mul_le_mul_of_nonneg_right
          (hk₀) hM₀),hb',?_⟩
        exact hb₀.trans (mul_le_mul_of_nonneg_right
          hk₀ (Real.sqrt_nonneg _)))
      hQ (hu.trans (mul_le_mul_of_nonneg_right hk₁ hM₀))
      (ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk₂ hM₀) (sq_nonneg v)) hβ.le))
      (hw.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk₃ hM₀) ha'.le))
    exact h.trans_eq (by dsimp only [Cbig]; ring)
  apply (le_div_iff₀ hd).mpr
  calc
    _ ≤ (Cbig*M₀/a)*(9*a) := mul_le_mul hmBig hd' hd.le
      (div_nonneg (mul_nonneg hCbig.le hM₀) ha'.le)
    _ = 9*Cbig*M₀ := by field_simp [ha'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      have hpos := mul_nonneg hC₀.le (add_nonneg zero_le_one hZlog)
      dsimp only [C]
      linarith only [hpos]) hM₀

/-- p.scr.decrease, L5991–L6079. -/
theorem ScreenDecrease.proof_of (hComplex : Bg.FormComplexify.Stmt)
    (hTwo : ScreenCommTwoBound.Stmt) (hOne : ScreenCommOneBound.Stmt) :
    ScreenDecrease.Stmt := by
  classical
  intro n L hn hL K hK
  obtain ⟨C,hC,hPlane⟩ := plane_decrease hComplex hTwo hOne n L hn hL K hK
  refine ⟨1+(planes n).card*C, by positivity, ?_⟩
  intro β B J hData t w k hk hb o H X r hH μ _ hμ M hM
  let h := √((r : ℝ)*(L : ℝ)^k)
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hData.1
  have hh : 0 < h := by dsimp [h,r]; positivity
  have hX : X.Nonempty := Finset.card_pos.mp (by
    rw [show X.card = L^k*L^k from square_card hb o]
    positivity)
  have hLog : 0 < 1+Real.log ((L : ℝ)^k/r) := by
    have hr : (0 : ℝ) < r := by dsimp [r]; positivity
    have hrS : (r : ℝ) ≤ (L : ℝ)^k := by
      rw [← Nat.cast_pow]
      exact_mod_cast Nat.le_of_dvd hb.1 (pow_dvd_pow L hk)
    linarith [Real.log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hrS))]
  let B₀ := C*M.toReal/(1+Real.log ((L : ℝ)^k/r))
  have h := trace_average (by omega : 0 < n) hβ hh hH X hX μ (C := B₀)
    (fun A hA => (hPlane β B J hData t w k hk hb o A hA μ hμ hM).trans_eq (by
      dsimp [B₀]; ring))
  refine h.trans ?_
  dsimp [B₀]
  have hcoef : (planes n).card*C ≤ 1+(planes n).card*C := by linarith
  calc
    _ = ((planes n).card*C)*(M.toReal/(1+Real.log ((L : ℝ)^k/r))) := by ring
    _ ≤ (1+(planes n).card*C)*(M.toReal/(1+Real.log ((L : ℝ)^k/r))) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by ring

end SigmaModel
