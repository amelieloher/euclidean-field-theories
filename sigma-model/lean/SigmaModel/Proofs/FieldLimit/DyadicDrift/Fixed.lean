module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.AtHistory
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Profile
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Smooth
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Weights
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Geometry
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.ComparisonAt
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.TowerTransfer
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.TransportAt
public import SigmaModel.Proofs.FieldLimit.KineticWeight.Proof
public import SigmaModel.Proofs.FieldLimit.ScoreTransport.Proof

/-! Fixed-scale assembly of L7981–L8082. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldDyadicDrift

theorem finish_fixed {n L k J : ℕ} [NeZero L] {T : ℕ → ℕ} [∀ i, NeZero (T i)]
    (hn : 3 ≤ n) (hL2 : 2 ≤ L) (ht : 3 ≤ T 0) (hkJ : k ≤ J)
    {β r p m : ℝ} (hβ : 0 < β) (hr : 0 < r) (hp : 2 < p)
    (hm1 : 1 ≤ m) (hmdef : m = r/(L : ℝ)^k)
    (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b S : ℕ → ℝ)
    (hcomp : (rectChain T T).IsCompatible g J)
    (hreg : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (hSk : 1 ≤ S k) (hSi : ∀ i ≤ k, S k ≤ S i)
    (hscale : m ≤ (L : ℝ)*(S k)^(1/6 : ℝ)) (hperiod : 8*m^2 < T k)
    (D : ℕ → LiftStepData n L)
    (hsmooth : ∀ i < k, LiftSmoothKernel ((D i).kernel (rectChain T T) i))
    (o : Lattice) (Q : Finset (Site (T 0) (T 0)))
    (ρ : ℝ → ℝ) (c : ℝ) (ζ h f : E2 → ℝ)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hf : ContDiff ℝ 4 f) (hj : fieldJet 4 f < ⊤)
    (V : (Site (T 0) (T 0) → Amb n) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hVeq : ∀ q, V (ambient q) = torusEnergy β q)
    (hcellQ : ∀ z, Bg.latticeRadius z ≤ 4*m^2 →
      square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) ⊆ Q)
    (Fclass : FormClass) (K : Lattice → ℝ) (hK : IsForm Fclass K)
    (Kp : Lattice → ℝ) (Cp Cmain Cw Cl Ck Ce Dch : ℝ)
    (hCp : 0 < Cp) (hCmain : 0 < Cmain) (hCw : 0 < Cw) (hCl : 0 ≤ Cl)
    (hCk : 0 < Ck) (hCe : 0 < Ce) (hDch : 0 ≤ Dch)
    (hweights : ∀ (m : ℝ), 1 ≤ m → ∀ f : E2 → ℝ, ContDiff ℝ 1 f → fieldJet 1 f < ⊤ →
      ∃ w : Lattice →₀ ℝ, (w : Lattice → ℝ) = fieldWeight m⁻¹ (fieldLocalize ζ h m f) ∧
        (∀ z ∈ w.support, Bg.latticeRadius z ≤ 4*m^2) ∧
        (∑ z ∈ w.support, |w z|) ≤ Cw*(fieldJet 1 f).toReal ∧
        Real.sqrt (∑ z ∈ w.support, w z^2) ≤ Cw*(fieldJet 1 f).toReal/m ∧
        ∀ a, (∑' z, |w z-w (z+a)|) ≤ Cw*(fieldJet 1 f).toReal/m*Bg.latticeRadius a)
    (hlap : ContDiff ℝ 1 (fieldLap f) ∧
      fieldJet 1 (fieldLap f) ≤ ENNReal.ofReal Cl * fieldJet 4 f)
    (hkin : let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      let d := fun z => m^2*(∑' a, K a*w (z+a)) -
        fieldWeight m⁻¹ (fieldLocalize ζ h m (fieldLap f)) z
      Summable (fun z => (1+Bg.latticeRadius z/m)*|d z|) ∧ (∑' z, d z) = 0 ∧
        (∑' z, (1+Bg.latticeRadius z/m)*|d z|) ≤
          Ck*(1+∑' a, |K a| * (1+Bg.latticeRadius a)^5)*(fieldJet 4 f).toReal/m^2)
    (hPe : Function.Even Kp) (hPm : HasSum Kp 1)
    (hPs : Summable (fun z => |Kp z| * (1+Bg.latticeRadius z)^2))
    (hPb : ∑' z, |Kp z| * (1+Bg.latticeRadius z)^2 ≤ Cp)
    (hchord : let X := rectChain T T
      let Obs := X.fieldObserved (n := n) (Fin.last k) o
      let ν := X.locHistoryLaw (n := n) g b β k
      ∀ z v, eLpNorm (fun q => Obs q (z+v)-Obs q z) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (Dch*Bg.latticeRadius v/Real.sqrt (S k)))
    (hErr : ∀ (i : Fin k) (α : LiftLabel ((rectChain T T).Grp k) n),
      letI : DecidableEq ((rectChain T T).Grp k) := Classical.decEq _
      let e := (rectChain T T).liftHistoryError D g b β (Fin.castLE hkJ i)
        (fun q => (rectChain T T).pointLiftedArray D q (i.val+1) k (by omega) (Pi.single α 1))
      let ν := (rectChain T T).locHistoryLaw g b β J
      MemLp e (ENNReal.ofReal p) ν ∧
        eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (Cmain*(S i)^(-4 : ℝ)))
    (herrsum : (∑ i : Fin k, (S i)^(-4 : ℝ)) ≤ Ce)
    (htow : ∀ i ≤ k, towerSide L (T k) k i = T i)
    (hscore' : let X' := rectChain (towerSide L (T k) k) (towerSide L (T k) k)
      ∀ z : Lattice, eLpNorm (fun q => X'.fieldScore g b β k ((X'.per k).proj z) q -
        S k • ∑' a, K a • (q ((X'.per k).proj (z+a)) : Amb n))
        (ENNReal.ofReal p) (X'.locMarginal g b β k) ≤ ENNReal.ofReal Cmain)
    (hobs : let T' := towerSide L (T k) k
      let X' := rectChain T' T'
      ∀ w : Lattice →₀ ℝ, Set.InjOn (fun z => (X'.per k).proj (o+z)) w.support →
      let Obs := X'.fieldObserved (Fin.last k) o
      let y := fun q : X'.LocHistory k n => ∑ z ∈ w.support,
        w z • mobDirection (L := L) ρ c S k
          (ambient (mobCellSpins (s := L^k) (fieldCorner (T' 0) (T' 0) (L^k) (o+z)) (q 0)))
      eLpNorm (fun q => Real.sqrt (S k) • (y q -
        ∑ z ∈ w.support, w z • ∑' v, Kp v • Obs q (z+v)))
        (ENNReal.ofReal p) (X'.locHistoryLaw g b β k) ≤ ENNReal.ofReal
          (Cmain*(Real.sqrt (∑ z ∈ w.support, w z^2)+(Real.sqrt (S k))⁻¹ *
            ∑ z ∈ w.support, |w z|)))
    (hLift : ∀ u : Amb n, ‖u‖ = 1 →
      let X := rectChain T T
      let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      let R := X.fieldRotation (Fin.last k) o w u
      let U := X.pointLifted g b (fun q => X.pointLiftedArray D q 0 k (Nat.zero_le _)) R
      let shift := fieldCorner (T 0) (T 0) (L^k) o
      let G := fun q : Site (T 0) (T 0) → Amb n =>
        inner ℝ u (fieldSmoothAmbient (L := L) ρ c S k m ζ h f (fun x => q (shift+x)))
      (∀ z, w z ≠ 0 → Bg.latticeRadius z ≤ 4*m^2) →
      (∀ q x, x ∉ Q → U q x = 0) ∧
      eLpNorm (fun η => ‖Real.sqrt (pointTime β r) • FormCalc.boxCls β Q (fieldGradient G) η -
        (m / ((L : ℝ)^k * Real.sqrt (S k/β))) • pointProjection β Q
          (fun q => FormCalc.oneArr fun x j => U q x j) η‖)
        (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
          ENNReal.ofReal (Cmain/m)*fieldJet 4 f) :
    let W := Cw*(1+Cl)
    let Kf := 120/Fclass.rate^5*Real.exp Fclass.rate*max Fclass.upper 0
    let Ak := Ck*(1+Kf)
    let Ebudget := 2*(n : ℝ)^2*Cmain*W*Ce
    let Ccmp := (L : ℝ)^3*Cmain*W + Dch*Ak + Cmain*W*(1+L) + W*Dch/2*Cp
    let Yf := fun f q => fieldSmoothAmbient (n := n) (L := L) ρ c S k m ζ h f
      (fun x => q (fieldCorner (T 0) (T 0) (L^k) o+x))
    eLpNorm (pointDual β r Q (fieldDriftSource β r V Yf f))
      (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
      ENNReal.ofReal ((n : ℝ)*(Cmain+(L : ℝ)^3*Ebudget+Ccmp)/m)*fieldJet 4 f := by
  classical
  intro W Kf Ak Ebudget Ccmp Yf
  let X := rectChain T T
  let ν := X.locHistoryLaw (n := n) g b β k
  let μ := torusLaw β (T 0) (T 0) n
  have hcompk : X.IsCompatible g k := fun i hi => hcomp i (hi.trans_le hkJ)
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β k X
    hcompk (fun i hi => hreg i (hi.trans_le hkJ))).1
  have hSpos : 0 < S k := by linarith
  have hmpos : 0 < m := by linarith
  have hW : 0 < W := by dsimp [W]; positivity
  have hAk : 0 ≤ Ak := by
    have := Fclass.rate_pos
    have := le_max_right Fclass.upper (0 : ℝ)
    dsimp [Ak,Kf]
    positivity
  have hEbudget : 0 ≤ Ebudget := by dsimp [Ebudget]; positivity
  have hCcmp : 0 ≤ Ccmp := by dsimp [Ccmp]; positivity
  have hscales := discrete_scale hm1 hSk (by exact_mod_cast (by omega : 1 ≤ L)) hscale
  obtain ⟨w, hw, hwr, hw₁, hw₂, hwd⟩ := hweights m hm1 f
    (hf.of_le (by norm_num)) ((jet_mono (by omega : 1 ≤ 4) f).trans_lt hj)
  obtain ⟨hlap1, hlapj⟩ := hlap
  have hlapfin := hlapj.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne).lt_top
  obtain ⟨v, hv, hvr, hv₁, hv₂, hvd⟩ := hweights m hm1 (fieldLap f) hlap1 hlapfin
  let Jb := (fieldJet 4 f).toReal
  have hJb : 0 ≤ Jb := ENNReal.toReal_nonneg
  have hj1 : (fieldJet 1 f).toReal ≤ Jb :=
    ENNReal.toReal_mono hj.ne (jet_mono (by omega) f)
  have hjlap : (fieldJet 1 (fieldLap f)).toReal ≤ Cl*Jb := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne) hlapj
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCl] at this
  have hwB : ∑ z ∈ w.support, |w z| ≤ W*Jb := hw₁.trans
    ((mul_le_mul_of_nonneg_left hj1 hCw.le).trans (by
      dsimp [W]
      nlinarith only [mul_nonneg hCw.le (mul_nonneg hCl hJb)]))
  have hvB : ∑ z ∈ v.support, |v z| ≤ W*Jb := hv₁.trans (by
    dsimp [W]
    nlinarith only [mul_nonneg hCw.le hJb, mul_le_mul_of_nonneg_left hjlap hCw.le])
  have hvB₂ : Real.sqrt (∑ z ∈ v.support, v z^2) ≤ W*Jb/m := hv₂.trans (by
    apply div_le_div_of_nonneg_right _ hmpos.le
    dsimp [W]
    nlinarith only [mul_nonneg hCw.le hJb, mul_le_mul_of_nonneg_left hjlap hCw.le])
  have hvBdiff (z : Lattice) : (∑' a, |v a - v (a+z)|) ≤ W*Jb/m*Bg.latticeRadius z :=
    (hvd z).trans (by
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ Bg.latticeRadius z from norm_nonneg _)
    apply div_le_div_of_nonneg_right _ hmpos.le
    dsimp [W]
    nlinarith only [mul_nonneg hCw.le hJb, mul_le_mul_of_nonneg_left hjlap hCw.le])
  have hcmp := comparison_at hn hL2 hp hm1 g Ag b S hcompk
    (fun i hi => hreg i (hi.trans_le hkJ)) hSk hscale hperiod o ρ c ζ h f
    Fclass K Kp hK Cp Cmain W Ck Dch Jb hCmain hW hCk hDch hJb
    w v hw hv hvr hwB hvB hvB₂ hvBdiff hkin hPe hPm hPs hPb hchord htow hscore' hobs
  let shift := fieldCorner (T 0) (T 0) (L^k) o
  let cscale := m / ((L : ℝ)^k * Real.sqrt (S k / β))
  have hfactor : Real.sqrt (pointTime β r)*cscale = m^2/Real.sqrt (S k) :=
    scale_factor hβ hr (by omega) hSpos hmdef
  have hYlap : Continuous (Yf (fieldLap f)) := ((FieldCouplingProof.fieldSmoothAmbient_smooth
    hζ hh hm1 hy (fieldLap f)).comp (contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _)).continuous
  have hEB := transport_at hn ht hkJ hβ hp g Ag b S hcomp hreg
    (fun i hi => hSpos.trans_le (hSi i hi)) D hsmooth o w hCmain.le hCe.le hwB hErr herrsum
  have hF (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun q => Yf f q i) ∧
      ∀ q x, x ∉ Q → ∀ j, fieldGradient (fun q => Yf f q i) q (fun _ => (x,j)) = 0 :=
    shifted_coordinate (ρ := ρ) (c := c) (S := S) o w hw hy Q (fun z hz => hcellQ z (hwr z hz)) i
  have hLt (i : Fin n) := hLift (EuclideanSpace.single i 1) (by simp)
    (fun z hz => hwr z (Finsupp.mem_support_iff.mpr (by rwa [hw])))
  have hLe (i : Fin n) : let A := X.fieldRotation (Fin.last k) o w (EuclideanSpace.single i 1)
      let U := X.pointLifted g b (fun q => X.pointLiftedArray D q 0 k (Nat.zero_le _)) A
      (∀ q x, x ∉ Q → U q x = 0) ∧
      eLpNorm (fun η => ‖Real.sqrt (pointTime β r) •
        FormCalc.boxCls β Q (fieldGradient (fun q => Yf f q i)) η -
          cscale • pointProjection β Q (fun q => FormCalc.oneArr (fun x j => U q x j)) η‖)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Cmain*Jb/m) := by
    have hh := hLt i
    rw [← hw] at hh
    have he : ENNReal.ofReal (Cmain/m)*fieldJet 4 f = ENNReal.ofReal (Cmain*Jb/m) := by
      calc
        _ = ENNReal.ofReal (Cmain/m)*ENNReal.ofReal Jb := by
          rw [show ENNReal.ofReal Jb = fieldJet 4 f from ENNReal.ofReal_toReal hj.ne]
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [he] at hh
    simpa [X, Yf, shift, EuclideanSpace.inner_single_left, cscale, μ] using hh
  have hμV : μ = Bg.spinEnergyLaw V := energy_law_eq β V hVeq
  have hh := at_history hn ht hβ hr hp (by positivity : 0 ≤ cscale)
    g Ag b hcompk (fun i hi => hreg i (hi.trans_le hkJ)) D hsmooth o w Q V Yf f hV hμV
    hF hYlap (by positivity : 0 ≤ Cmain*Jb/m) (by positivity : 0 ≤ Ebudget*Jb)
    (by positivity : 0 ≤ Ccmp*Jb/m) hLe hEB (by rwa [hfactor])
  refine hh.trans ?_
  rw [← ENNReal.ofReal_toReal hj.ne, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hfactor]
  calc
    _ ≤ (n : ℝ)*(Cmain*Jb/m + (L : ℝ)^3/m*(Ebudget*Jb) + Ccmp*Jb/m) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      linarith only [mul_le_mul_of_nonneg_right hscales.1 (mul_nonneg hEbudget hJb)]
    _ = _ := by field_simp; ring

end SigmaModel.FieldDyadicDrift




