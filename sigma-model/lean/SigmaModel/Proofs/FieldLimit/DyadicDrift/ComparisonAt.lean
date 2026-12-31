module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.MomentComparison
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.TowerTransfer
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Geometry
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Smooth
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Score
public import SigmaModel.Proofs.Tools.History.Norms

/-! The two comparisons on the same stopped history, L7981–L7991 and L8077–L8081. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

theorem comparison_at {n L k : ℕ} [NeZero L] {T : ℕ → ℕ} [∀ i, NeZero (T i)]
    (hn : 3 ≤ n) (hL2 : 2 ≤ L) {β p m : ℝ} (hp : 2 < p) (hm1 : 1 ≤ m)
    (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b S : ℕ → ℝ)
    (hcompk : (rectChain T T).IsCompatible g k)
    (hreg : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (hSk : 1 ≤ S k) (hscale : m ≤ (L : ℝ)*(S k)^(1/6 : ℝ))
    (hperiod : 8*m^2 < T k) (o : Lattice)
    (ρ : ℝ → ℝ) (c : ℝ) (ζ h f : E2 → ℝ)
    (Fclass : FormClass) (K Kp : Lattice → ℝ) (hK : IsForm Fclass K)
    (Cp Cmain W Ck Dch Jb : ℝ)
    (hCmain : 0 < Cmain) (hW : 0 < W)
    (hCk : 0 < Ck) (hDch : 0 ≤ Dch) (hJb : 0 ≤ Jb)
    (w v : Lattice →₀ ℝ)
    (hw : (w : Lattice → ℝ) = fieldWeight m⁻¹ (fieldLocalize ζ h m f))
    (hv : (v : Lattice → ℝ) = fieldWeight m⁻¹ (fieldLocalize ζ h m (fieldLap f)))
    (hvr : ∀ z ∈ v.support, Bg.latticeRadius z ≤ 4*m^2)
    (hwB : ∑ z ∈ w.support, |w z| ≤ W*Jb)
    (hvB : ∑ z ∈ v.support, |v z| ≤ W*Jb)
    (hvB₂ : Real.sqrt (∑ z ∈ v.support, v z^2) ≤ W*Jb/m)
    (hvBdiff : ∀ z, (∑' a, |v a-v (a+z)|) ≤ W*Jb/m*Bg.latticeRadius z)
    (hkin : let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      let d := fun z => m^2*(∑' a, K a*w (z+a)) -
        fieldWeight m⁻¹ (fieldLocalize ζ h m (fieldLap f)) z
      Summable (fun z => (1+Bg.latticeRadius z/m)*|d z|) ∧ (∑' z, d z) = 0 ∧
        (∑' z, (1+Bg.latticeRadius z/m)*|d z|) ≤
          Ck*(1+∑' a, |K a| * (1+Bg.latticeRadius a)^5)*Jb/m^2)
    (hPe : Function.Even Kp) (hPm : HasSum Kp 1)
    (hPs : Summable (fun z => |Kp z| * (1+Bg.latticeRadius z)^2))
    (hPb : ∑' z, |Kp z| * (1+Bg.latticeRadius z)^2 ≤ Cp)
    (hchord : let X := rectChain T T
      let Obs := X.fieldObserved (n := n) (Fin.last k) o
      let ν := X.locHistoryLaw (n := n) g b β k
      ∀ z a, eLpNorm (fun q => Obs q (z+a)-Obs q z) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (Dch*Bg.latticeRadius a/Real.sqrt (S k)))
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
            ∑ z ∈ w.support, |w z|))) :
    let X := rectChain T T
    let ν := X.locHistoryLaw (n := n) g b β k
    let Kf := 120/Fclass.rate^5*Real.exp Fclass.rate*max Fclass.upper 0
    let Ak := Ck*(1+Kf)
    let Ccmp := (L : ℝ)^3*Cmain*W + Dch*Ak + Cmain*W*(1+L) + W*Dch/2*Cp
    let Yf := fun f q => fieldSmoothAmbient (n := n) (L := L) ρ c S k m ζ h f
      (fun x => q (fieldCorner (T 0) (T 0) (L^k) o+x))
    eLpNorm (fun q : X.LocHistory k n => (m^2/Real.sqrt (S k)) • (∑ z ∈ w.support,
      w z • X.fieldScore g b β k ((X.per k).proj (o+z)) (q (Fin.last k))) -
        Yf (fieldLap f) (ambient (q 0))) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (Ccmp*Jb/m) := by
  classical
  intro X ν Kf Ak Ccmp Yf
  let Obs := X.fieldObserved (n := n) (Fin.last k) o
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β k X hcompk hreg).1
  have hAk : 0 ≤ Ak := by
    have := Fclass.rate_pos
    have := le_max_right Fclass.upper (0 : ℝ)
    dsimp [Ak,Kf]
    positivity
  let T' := towerSide L (T k) k
  let X' := rectChain T' T'
  have hvinj := support_injective hperiod o v hvr
  have hvinj' : Set.InjOn (fun z => (X'.per k).proj (o+z)) v.support := by
    have ht : T' k = T k := htow k le_rfl
    change Set.InjOn (fun z => (Periods.square (T' k) (T' k)).proj (o+z)) v.support
    rw [ht]
    exact hvinj
  have hobs' := observed_transfer g b β T' T htow ρ c S p
    (Cmain * (Real.sqrt (∑ z ∈ v.support, v z^2) +
      (Real.sqrt (S k))⁻¹ * ∑ z ∈ v.support, |v z|))
    (Kp) o v (hobs v hvinj')
  have hKscore (z : Lattice) := score_transfer g b β T' T htow (K) (S k)
    Cmain p (o+z) (hscore' (o+z))
  have hKscoreHist (z : Lattice) :
      eLpNorm (fun q => X.fieldScore g b β k ((X.per k).proj (o+z)) (q (Fin.last k)) -
        S k • ∑' a, K a • Obs q (z+a)) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal Cmain := by
    let G := fun q : Config (X.Grp k) n => X.fieldScore g b β k ((X.per k).proj (o+z)) q -
        S k • ∑' a, K a • (q ((X.per k).proj (o+z+a)) : Amb n)
    have hG : Measurable G := by
      apply Measurable.sub
      · exact (fieldScore_continuous hn g b β Ag hcompk
          (hreg) _).measurable
      · have hterm (a : Lattice) : Measurable (fun q : Config (X.Grp k) n =>
            K a • (q ((X.per k).proj (o+z+a)) : Amb n)) := by
          have he : Measurable (fun q : Config (X.Grp k) n =>
              (q ((X.per k).proj (o+z+a)) : Amb n)) :=
            (continuous_subtype_val.comp (continuous_apply _)).measurable
          exact he.const_smul (K a)
        exact (Measurable.tsum hterm).const_smul (S k)
    have hnorm := Tools.history_level_eLpNorm (β := β) hn hcompk (fun i hi => hreg i hi)
      (Fin.last k) (ENNReal.ofReal p) G hG.aestronglyMeasurable
    simpa only [G, Obs, TorusChain.fieldObserved, add_assoc, Fin.val_last] using
      hnorm.le.trans (hKscore z)
  have hKf' := form_weight hK
  have hKabs : Summable (fun z => |K z|) := hKf'.1.of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun z => le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (show 0 ≤ Bg.latticeRadius z from norm_nonneg _))))
  have hdw := hkin
  dsimp only at hdw
  rw [← hw, ← hv] at hdw
  let shift := fieldCorner (T 0) (T 0) (L^k) o
  have hYobs : eLpNorm (fun q : X.LocHistory k n => Yf (fieldLap f) (ambient (q 0)) -
      Real.sqrt (S k) • ∑ z ∈ v.support, v z • ∑' a, Kp a •
        Obs q (z+a)) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal
          (Cmain * (Real.sqrt (∑ z ∈ v.support, v z^2) +
            (Real.sqrt (S k))⁻¹ * ∑ z ∈ v.support, |v z|)) := by
    have heq (q : X.LocHistory k n) : Yf (fieldLap f) (ambient (q 0)) =
        Real.sqrt (S k) • ∑ z ∈ v.support, v z •
          mobDirection (L := L) ρ c S k (ambient (mobCellSpins
            (fieldCorner (T 0) (T 0) (L^k) (o+z)) (q 0))) :=
      shifted_field_sum (ρ := ρ) (c := c) (S := S) o v hv
        (ambient (q 0) : Site (T 0) (T 0) → Amb n)
    simp_rw [heq]
    simpa only [smul_sub, Obs] using hobs'
  exact comparison_budget (by linarith only [hp]) hm1 hSk (show (1:ℝ) ≤ L by exact_mod_cast
    (by omega : 1 ≤ L)) hscale hJb hCmain.le hCmain.le hDch hW.le hAk
    (K) (Kp) w v Obs
    (fun q z => X.fieldScore g b β k ((X.per k).proj (o+z)) (q (Fin.last k)))
    (fun q => Yf (fieldLap f) (ambient (q 0))) hKabs
    (ObsEdgeLift.form_even hK) hPs hPm.tsum_eq hPe hPb
    (fun z => (continuous_subtype_val.comp ((continuous_apply _).comp
      (continuous_apply _))).measurable) (fun q z => by simp [Obs, TorusChain.fieldObserved])
    hchord hwB hvB hvB₂ hvBdiff hKscoreHist hYobs
    ⟨hdw.1, hdw.2.1, hdw.2.2.trans (by
      dsimp [Ak]
      gcongr
      exact hKf'.2.trans (by
        dsimp [Kf]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by
          have := Fclass.rate_pos
          positivity)))⟩

end SigmaModel.FieldDyadicDrift



