module

public import SigmaModel.Proofs.Mob.Radial.TorusFixed
public import SigmaModel.Proofs.Mob.Radial.LengthMoment
public import SigmaModel.Proofs.Mob.Radial.CalibrationChoice
public import SigmaModel.Proofs.Spin.Contraction.Closed.SpinCentredContraction
public import SigmaModel.Proofs.Spin.Divergence.Proof
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction
public import SigmaModel.Proofs.Mob.Reference.Closed.MobReference
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness

/-!
# MobRadial
p.mob.radial, L5163–L5169, proof L5170–L5264. The fixed-moment
continuation is calibrated at the first logarithmic depth on the full weak period.
-/

public section

namespace SigmaModel

open MeasureTheory SpinPredictionBounds SpinGrouped MobRadialBounds MobMeanProof
open scoped ENNReal NNReal

private theorem radial_zero {n t w d : ℕ} (Ψ : Amb n → Amb n) (ψ : ℝ → ℝ)
    (hΨ : MobRadialTest Ψ ψ) {β : ℝ} (hβ : 0 < β) (a : Site t w)
    (q : Config (Site t w) n) :
    mobAverage a 1 d (fun z => Ψ (mobMean (mobAmplitude n β β) (square z 1) q) -
      ψ 1 • mobMean (mobAmplitude n β β) (square z 1) q) = 0 := by
  obtain ⟨_,_,δ,hδ,_,he⟩ := hΨ
  have hzero z : Ψ (mobMean (mobAmplitude n β β) (square z 1) q) -
      ψ 1 • mobMean (mobAmplitude n β β) (square z 1) q = 0 := by
    have hq : ‖(q z : Amb n)‖ = 1 := by simp
    have hmean : mobMean (mobAmplitude n β β) (square z 1) q = (q z : Amb n) := by
      simp [mobMean,mobAmplitude,spinAmplitude,div_self hβ.ne',square]
      change (q (z+0) : Amb n) = q z
      rw [add_zero]
    rw [hmean,he _ (by rw [hq]; simpa using hδ),hq]
    simp
  unfold mobAverage
  simp only [hzero,Finset.sum_const_zero,smul_zero]

theorem MobRadial.proof_of (hRed : MobRadialReduction.Stmt) : MobRadial.Stmt := by
  classical
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lr,hLr,Hr⟩ := fixed_torus (fixed_moment SpinPrediction.proof MobReference.proof hRed
    SpinCentredContraction.proof SpinDivergenceTransfer.proof)
    n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ll,hLl,Hl⟩ := length_moments SpinMeanCloseness.proof n hn φ hφ Ag F
  refine ⟨max Lr Ll,hLr.trans (le_max_left _ _),?_⟩
  intro L _ hL hdy K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by have := hLr.trans ((le_max_left _ _).trans hL); omega
  obtain ⟨H₀,hH₀,Hr⟩ := Hr L ((le_max_left _ _).trans hL) hdy K A σ hA hK
    κ C₀ O ε P D M₀ hP hM₀
  refine ⟨H₀,hH₀,?_⟩
  intro H hH Ψ ψ hΨ M hM
  obtain ⟨G,hG,Hr⟩ := Hr H hH Ψ ψ hΨ M hM
  let Cgap := G+(Real.log 2)⁻¹
  have hG' : 0 < Cgap := by dsimp [Cgap]; positivity
  obtain ⟨Tcomp,hTcomp,Hcomp⟩ := logarithmic_comparison n L hn hL₂ Cgap hG'.le
  obtain ⟨Cψ,m,hCψ,hm,Hψ⟩ := radial_moment hΨ
  -- The constants of the pointwise growth estimate do not depend on the period.
  obtain ⟨C₂,P₂,hC₂,hP₂,H₂⟩ := Hr 2 le_rfl
  have hmp : 1 ≤ (m:ℝ≥0)*2 := by
    exact le_trans (by norm_num : (1:ℝ≥0) ≤ 2)
      (le_mul_of_one_le_left (by norm_num) (by exact_mod_cast hm))
  obtain ⟨Cl,Pl,hCl,hPl,Hl₂⟩ := Hl L ((le_max_right _ _).trans hL) hdy K σ A P D H M₀ hA hK
    (hH₀.trans hH) hM₀.le ((m:ℝ≥0)*2) hmp
  let Pcal := max P₂ Pl
  have hPcal : 0 < Pcal := hP₂.trans_le (le_max_left _ _)
  obtain ⟨B₂,hB₂,H₂⟩ := H₂ Pcal (le_max_left _ _)
  obtain ⟨Bl,hBl,Hl₂⟩ := Hl₂ Pcal (le_max_right _ _)
  let δ := (1/2:ℝ)^spinNu n 1/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let Ca := (C₂+Cψ*Cl)/δ
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  let R := fun β => 3*L^gridTop n L H β
  let : ∀ β, NeZero (R β) := fun β => ⟨by dsimp [R]; positivity⟩
  let x := remainingAt n L
  let j₀ := fun β i => i+⌈G*Real.log (x β i)⌉₊
  let Q (β : ℝ) (i : ℕ) (a : ℝ) : Prop :=
    eLpNorm (radialRead Ψ (mobAmplitude n β (x β i)) (0 : Site (R β) (R β))
        (L^i) (L^(j₀ β i-i)) -
      a • linearRead (mobAmplitude n β (x β i)) (0 : Site (R β) (R β))
        (L^i) (L^(j₀ β i-i))) 2 (torusLaw β (R β) (R β) n) ≤
      ENNReal.ofReal (C₂*(x β i)^(-M))
  let α := fun β i => if i = 0 then ψ 1 else
    if h : ∃ a, Q β i a then Classical.choose h else ψ 1
  refine ⟨Cgap,Ca,hG',hCa,α,fun β => by simp [α],?_⟩
  intro p hp
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hp' : 2 ≤ p.toNNReal := by rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hp₀]; exact hp
  obtain ⟨Cp,Pp,hCp,hPp,Hp⟩ := Hr p hp
  obtain ⟨Clp,Plp,hClp,hPlp,Hlp⟩ := Hl L ((le_max_right _ _).trans hL) hdy K σ A P D H M₀ hA hK
    (hH₀.trans hH) hM₀.le p.toNNReal (one_le_two.trans hp')
  let Pmin := max Pp Plp
  let C := Cp+(C₂+Cp)/δ*(1+Clp)
  refine ⟨C,Pmin,by dsimp [C]; positivity,hPp.trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  obtain ⟨Bp,hBp,Hp⟩ := Hp Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Blp,hBlp,Hlp⟩ := Hlp Pper ((le_max_right _ _).trans hPper)
  let Pfull := max Pcal Pper
  obtain ⟨Bfull,hBfull,Hfull⟩ := full_mob_window n L hn hL₂ H Pfull
    (hH₀.trans hH) (hPcal.trans_le (le_max_left _ _))
  let Bmin := max (max (max B₂ Bl) (max Bp Blp)) (max (max Bfull Tcomp) (2*Cl+4))
  refine ⟨Bmin,hBfull.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_right _ _))),?_⟩
  intro β b B Y s setup i k hik hk hBk hg
  have hsc r (hr : r ≤ s.N) := (setup.strength r hr).2.1
  have hβ : 0 < β := by linarith only [setup.beta_ge,hH₀.trans hH]
  have hB0 : B 0 = β := by
    have hh := hsc 0 (Nat.zero_le _)
    rw [pow_zero] at hh
    exact isRemaining_unique hn hh (isRemaining_one hh.2.1)
  have hanti {r l : ℕ} (hrl : r ≤ l) (hl : l ≤ s.N) : B l ≤ B r :=
    remaining_anti hn hL₂ (hsc r (hrl.trans hl)) (hsc l hl) hrl
  have hBk' := hBk
  simp only [Bmin,max_le_iff] at hBk'
  obtain ⟨⟨⟨hb₂,hbl⟩,⟨hbp,hblp⟩⟩,⟨⟨hbfull,hbcomp⟩,hblarge⟩⟩ := hBk'
  have hx : 2 ≤ B i := by linarith only [hblarge,hCl,hanti hik hk]
  have hxpos : 0 < B i := by linarith only [hx]
  have hxeq : x β i = B i := remainingAt_eq hn (hsc i (hik.trans hk))
  by_cases hi : i = 0
  · subst i
    refine ⟨by simp [α]; positivity,fun t w _ _ win a => ?_⟩
    have he : (fun q : Config (Site t w) n => mobAverage a (L^0) (L^(k-0))
        (fun z => Ψ (mobMean (mobAmplitude n β (B 0)) (square z (L^0)) q) -
          α β 0 • mobMean (mobAmplitude n β (B 0)) (square z (L^0)) q)) = 0 := by
      funext q
      rw [hB0,pow_zero,Nat.sub_zero]
      simpa [α] using radial_zero Ψ ψ hΨ hβ a q
    change eLpNorm _ _ _ ≤ _
    rw [he,eLpNorm_zero]
    positivity
  -- Use exactly the same first admissible depth for the moment-two coefficient.
  let j := j₀ β i
  have hjdef : j = i+⌈G*Real.log (B i)⌉₊ := by dsimp [j,j₀]; rw [hxeq]
  obtain ⟨hgj,hspan,Hjk⟩ := calibrating_depth hG hx i
  have hjk : j ≤ k := by rw [hjdef]; exact Hjk k hik hg
  have hij : i ≤ j := by rw [hjdef]; omega
  have hjN := hjk.trans hk
  have hgj' : G*Real.log (B i) ≤ ((j-i:ℕ):ℝ) := by rw [hjdef]; exact hgj
  have hjcomp := Hcomp (hsc i (hik.trans hk)) (hsc j hjN) hij
    (hbcomp.trans (hanti hjk hk)) (by rw [hjdef]; exact hspan)
  have hb_j : B k ≤ B j := hanti hjk hk
  have hb_i : B k ≤ B i := hanti hik hk
  have hwinj := Hfull β setup.beta_ge j hjN (B j) (hsc j hjN) (hbfull.trans hb_j)
  have hwini := Hfull β setup.beta_ge i (hik.trans hk) (B i) (hsc i (hik.trans hk))
    (hbfull.trans hb_i)
  have hwinjcal := mob_window_weaken (by linarith only [hb_j,hblarge,hCl])
    (le_max_left Pcal Pper) hwinj
  have hwincal := mob_window_weaken (by linarith only [hb_i,hblarge,hCl])
    (le_max_left Pcal Pper) hwini
  have hwinjp := mob_window_weaken (by linarith only [hb_j,hblarge,hCl])
    (le_max_right Pcal Pper) hwinj
  obtain ⟨a₂,Ha₂⟩ := H₂ β b B Y setup i
  have ha₂ := Ha₂ j hij hjN (hb₂.trans hb_j) hgj' (R β) (R β) hwinjcal 0
  have hex : ∃ a, Q β i a := by
    refine ⟨a₂,?_⟩
    unfold Q
    rw [hxeq]
    change eLpNorm (fun q : Config (Site (R β) (R β)) n =>
      radialRead Ψ (mobAmplitude n β (B i)) 0 (L^i) (L^(j-i)) q -
        a₂ • linearRead (mobAmplitude n β (B i)) 0 (L^i) (L^(j-i)) q) 2 _ ≤ _
    simpa only [radial_error_eq,ENNReal.ofReal_ofNat] using ha₂
  have hα := Classical.choose_spec hex
  have hα' : Q β i (α β i) := by simpa only [α,ite_eq_right hi,dite_eq_left hex] using hα
  obtain ⟨ap,Hap⟩ := Hp β b B Y setup i
  have hapj := Hap j hij hjN (hbp.trans hb_j) hgj' (R β) (R β) hwinjp 0
  let Z := mobAmplitude n β (B i)
  let Zj := mobAmplitude n β (B j)
  have hZ : 0 < Z := by unfold Z mobAmplitude spinAmplitude; positivity
  have hBj : 0 < B j := by linarith only [hb_j,hblarge,hCl]
  have hZj : 0 < Zj := by unfold Zj mobAmplitude spinAmplitude; positivity
  let μ := torusLaw β (R β) (R β) n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β (R β) (R β)
  let X := linearRead Z (0 : Site (R β) (R β)) (L^i) (L^(j-i)) (n := n)
  let Yread := radialRead Ψ Z (0 : Site (R β) (R β)) (L^i) (L^(j-i))
  have hprod : L^i*L^(j-i) = L^j := by rw [← pow_add,Nat.add_sub_of_le hij]
  have hlenj := Hl₂ β b B Y κ C₀ (SpinMeanSetup.ofRegular setup) j hjN (hbl.trans hb_j)
    (R β) (R β) hwinjcal 0
  have hlenj₂ : SpinLpLe μ 2 (fun q => ‖mobMean Zj (square 0 (L^j)) q‖-1) (Cl/B j) := by
    refine ⟨hlenj.1,?_⟩
    have hge : (2:ℝ≥0) ≤ (m:ℝ≥0)*2 :=
      le_mul_of_one_le_left (by norm_num) (by exact_mod_cast hm)
    have hge' : (2:ℝ≥0∞) ≤ ((m:ℝ≥0)*2) := by exact_mod_cast hge
    exact (eLpNorm_le_eLpNorm_of_exponent_le hge').trans hlenj.2
  obtain ⟨hX,hXlo⟩ := linear_read_moments (μ := μ) (s := L^i) (d := L^(j-i))
    (pow_pos (NeZero.pos L) i)
    (pow_pos (NeZero.pos L) _) (by rw [hprod]; exact hwinj.2.2.2.2.1)
    (by rw [hprod]; exact hwinj.2.2.2.2.1) 2 (by norm_num) 0 Z Zj (Cl/B j) hZ hZj
    (by positivity) (by rw [hprod]; exact hlenj₂)
  have hlenhalf : Cl/B j ≤ 1/2 := (div_le_iff₀ hBj).2 (by linarith only [hb_j,hblarge,hCl])
  have hratio := amplitude_ratio_bounds n hn hβ hxpos hBj hjcomp.2
  have hXlower : δ ≤ lpNorm X 2 μ := by
    refine le_trans ?_ hXlo
    dsimp [δ]
    rw [div_eq_mul_inv]
    exact mul_le_mul (hratio.2.2 hjcomp.1) (by linarith only [hlenhalf])
      (by norm_num) hratio.1.le
  have hα₂ : SpinLpLe μ 2 (Yread-α β i • X) (C₂*(B i)^(-M)) := by
    refine ⟨(radial_read_measurable Ψ hΨ.1 Z 0 _ _).sub
      ((linear_read_measurable Z 0 _ _).const_smul _),?_⟩
    unfold Q at hα'
    rw [ENNReal.coe_ofNat]
    rw [hxeq] at hα'
    exact hα'
  have hap₂ : SpinLpLe μ 2 (Yread-ap • X) (Cp*(B i)^(-M)) := by
    refine ⟨(radial_read_measurable Ψ hΨ.1 Z 0 _ _).sub
      ((linear_read_measurable Z 0 _ _).const_smul _),?_⟩
    rw [ENNReal.coe_ofNat]
    have hpp : (2:ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hp
    refine (eLpNorm_le_eLpNorm_of_exponent_le hpp).trans ?_
    have he : (Yread-ap • X) = fun q => mobAverage 0 (L^i) (L^(j-i)) (fun z =>
        Ψ (mobMean Z (square z (L^i)) q)-ap • mobMean Z (square z (L^i)) q) := by
      funext q
      exact (radial_error_eq Ψ Z ap 0 (L^i) (L^(j-i)) q).symm
    rw [he]
    exact hapj
  -- Bound the test's departure from its aligned coefficient at moment two.
  have hlen_i z := Hl₂ β b B Y κ C₀ (SpinMeanSetup.ofRegular setup) i (hik.trans hk)
    (hbl.trans hb_i) (R β) (R β) hwincal z
  have hψ₂ : SpinLpLe μ 2 (Yread-ψ 1 • X) (Cψ*Cl/B i) := by
    have hW : 0 ≤ Cl/B i := by positivity
    have hW₁ : Cl/B i ≤ 1 := (div_le_one hxpos).2
      (by linarith only [hb_i,hblarge,hCl])
    have hrad z := Hψ μ 2 (by norm_num)
      (fun q : Config (Site (R β) (R β)) n => mobMean Z (square z (L^i)) q)
      (measurable_mobMean _ _).stronglyMeasurable (Cl/B i) hW hW₁ (hlen_i z)
    have hh := mobAverage_lp (μ := μ) (p := 2) (by norm_num) 0 (L^i) (L^(j-i))
      (pow_pos (NeZero.pos L) _) (fun z q => Ψ (mobMean Z (square z (L^i)) q) -
        ψ 1 • mobMean Z (square z (L^i)) q) (Cψ*(Cl/B i)) (by positivity) hrad
    have hh' : SpinLpLe μ 2 (Yread-ψ 1 • X) (Cψ*(Cl/B i)) := by
      convert hh using 1
      funext q
      exact (radial_error_eq Ψ Z (ψ 1) 0 (L^i) (L^(j-i)) q).symm
    exact hh'.mono (by ring_nf; exact le_rfl)
  have hc := compare_coefficients (X := X) (Y := Yread) (a := α β i) (b := ap)
    (ψ := ψ 1) (x := B i) (M := M) (δ := δ) (Cψ := Cψ*Cl) (by linarith only [hx])
    (by linarith only [hM]) hδ hC₂ hCp (by positivity) hXlower hX hα₂ hap₂ hψ₂
  refine ⟨hc.1,?_⟩
  intro t w _ _ win a
  have hg' : G*Real.log (B i) ≤ ((k-i:ℕ):ℝ) := by
    have hlog := Real.log_nonneg (by linarith only [hx] : 1 ≤ B i)
    exact (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))) hlog).trans hg
  have hpbound := Hap k hik hk hbp hg' t w win a
  have hlenk := Hlp β b B Y κ C₀ (SpinMeanSetup.ofRegular setup) k hk hblp t w win a
  let μk := torusLaw β t w n
  let : IsProbabilityMeasure μk := isProbabilityMeasure_torusLaw (by omega) β t w
  let Xk := linearRead Z a (L^i) (L^(k-i)) (n := n)
  let Yk := radialRead Ψ Z a (L^i) (L^(k-i))
  let Zk := mobAmplitude n β (B k)
  have hBkp : 0 < B k := by linarith only [hblarge,hCl]
  have hZk : 0 < Zk := by unfold Zk mobAmplitude spinAmplitude; positivity
  have hpows : L^i*L^(k-i) = L^k := by rw [← pow_add,Nat.add_sub_of_le hik]
  have hXk := (linear_read_moments (pow_pos (NeZero.pos L) i)
    (pow_pos (NeZero.pos L) _) (by rw [hpows]; linarith [win.2.2.2.1])
    (by rw [hpows]; exact win.2.2.2.2.1) p.toNNReal (one_le_two.trans hp') a Z Zk
    (Clp/B k) hZ hZk (by positivity) (by rw [hpows]; exact hlenk)).1
  have hrat := (amplitude_ratio_bounds n hn hβ hxpos hBkp hb_i).2.1
  have hXk' : SpinLpLe μk p.toNNReal Xk (1+Clp) := by
    refine hXk.mono ?_
    have hClp' : Clp/B k ≤ Clp := div_le_self hClp (by linarith only [hblarge,hCl])
    exact (mul_le_mul_of_nonneg_right hrat (by positivity)).trans (by linarith only [hClp'])
  have hE : SpinLpLe μk p.toNNReal (Yk-ap • Xk) (Cp*(B i)^(-M)) := by
    refine ⟨(radial_read_measurable Ψ hΨ.1 Z a _ _).sub
      ((linear_read_measurable Z a _ _).const_smul _),?_⟩
    rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ hp₀]
    have he : (Yk-ap • Xk) = fun q => mobAverage a (L^i) (L^(k-i)) (fun z =>
        Ψ (mobMean Z (square z (L^i)) q)-ap • mobMean Z (square z (L^i)) q) := by
      funext q
      exact (radial_error_eq Ψ Z ap a (L^i) (L^(k-i)) q).symm
    rw [he]
    exact hpbound
  have hcoef : |ap-α β i| ≤ ((C₂+Cp)/δ)*(B i)^(-M) := by
    rw [abs_sub_comm]
    exact hc.2
  have hS := (hXk'.smul (ap-α β i)).mono
    (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ 1+Clp))
  have hsum := lp_sub_triangle (one_le_two.trans hp') (by positivity : 0 ≤ Cp*(B i)^(-M))
    (by positivity : 0 ≤ ((C₂+Cp)/δ)*(B i)^(-M)*(1+Clp)) hE hS
  have heq : Yk-α β i • Xk = (Yk-ap • Xk)+(ap-α β i) • Xk := by rw [sub_smul]; abel
  rw [← heq] at hsum
  have hfinal : SpinLpLe μk p.toNNReal (Yk-α β i • Xk) (C*(B i)^(-M)) :=
    hsum.mono (by dsimp [C]; ring_nf; exact le_rfl)
  have hh := hfinal.2
  rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ hp₀] at hh
  have he : (Yk-α β i • Xk) = fun q => mobAverage a (L^i) (L^(k-i)) (fun z =>
      Ψ (mobMean Z (square z (L^i)) q)-α β i • mobMean Z (square z (L^i)) q) := by
    funext q
    exact (radial_error_eq Ψ Z (α β i) a (L^i) (L^(k-i)) q).symm
  rw [he] at hh
  exact hh

end SigmaModel
