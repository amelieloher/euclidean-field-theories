module

public import SigmaModel.Proofs.Cost.FixedRotation.Assembly
public import SigmaModel.Proofs.Cost.FixedRotation.Horizontal
public import SigmaModel.Proofs.Cost.Copied.Scales

/-! Apply the local fixed-rotation estimates and sum their lifts (L4953–L4988). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.CostFixedRotation

open FormCalc Bg.MixedNorm CostLiftOne CostTraceLow CostPathLength

variable {n J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "g" => fun _ => ordinaryGrid φ L

/-- The bounds furnished by the copied unit rotation and the lifted one-label estimate. -/
structure CostBounds (D : ℕ → LiftStepData n L) (b B : ℕ → ℝ)
    (β r m q Cv Ch : ℝ) (j k : ℕ) (a : G) (v : ℕ) (w : ℕ → ℕ) : Prop where
  unit : ∀ i ≤ k, ∀ F : FutureArray X n J i,
    (X).pinDescendants g i F.sites ⊆
      (square (a+((v : ZMod (t 0)),(v : ZMod (t 0)))) (L^j-2*v) : Set G) →
    (∀ ω x, ‖liftAtSite (F.coeff ω) x‖ ≤ 1 ∧
      ∀ h : i ≤ J, liftGenerator (F.coeff ω) x (ω ⟨i,by omega⟩ x) = 0) →
    slowNorm β r (square a (L^j)) (2*m) ((X).pinHatOne D g b i F.coeff)
      (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (Cv * (L : ℝ)^j * Real.sqrt (B i/β) * B i^(-7 : ℝ))
  label : ∀ i < k, ∀ F : FutureArray X n J i,
    (X).pinDescendants g i F.sites ⊆
      (square (a+((w i : ZMod (t 0)),(w i : ZMod (t 0)))) (L^j-2*w i) : Set G) →
    slowNorm β r (square a (L^j)) (2*m) ((X).pinHatOne D g b i F.coeff)
      (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (Ch * (L : ℝ)^i * Real.sqrt (B i/β) *
        squareNorm ((X).locHistoryLaw g b β J) q (fun α ω => F.coeff ω α))

theorem scaled_sites {i : ℕ} (F : FutureArray X n J i) (c : ℝ) :
    (F.scale c).sites ⊆ F.sites := by
  rintro x ⟨ω,τ,h⟩
  refine ⟨ω,τ,?_⟩
  intro hz
  apply h
  simp [FutureArray.scale,hz]

theorem vertical_cost (D : ℕ → LiftStepData n L) (b B Ag : ℕ → ℝ)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (β r m q Cv Ch : ℝ) (j k : ℕ) (a : G) (v : ℕ) (w : ℕ → ℕ)
    (bounds : CostBounds (t := t) (φ := φ) (J := J) D b B β r m q Cv Ch j k a v w)
    (i : ℕ) (hi : i ≤ k) (hiJ : i ≤ J) (hs : ∀ l < i, LiftSmoothKernel ((D l).kernel X l))
    (F : FutureArray X n J i) (c : ℝ) (hc : 0 < c) (hCv : 0 ≤ Cv) (hB : 0 < B i)
    (hF : ∀ ω x, ‖liftAtSite (F.coeff ω) x‖ ≤ c)
    (hfix : ∀ ω x, liftGenerator (F.coeff ω) x (ω ⟨i,by omega⟩ x) = 0)
    (hS : (X).pinDescendants g i F.sites ⊆
      (square (a+((v : ZMod (t 0)),(v : ZMod (t 0)))) (L^j-2*v) : Set G)) :
    slowNorm β r (square a (L^j)) (2*m) ((X).pinHatOne D g b i F.coeff)
      (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (c * (Cv * (L : ℝ)^j * Real.sqrt (B i/β) * B i^(-7 : ℝ))) := by
  apply scaled_back D g b Ag hn hreg β r (2*m) _ hiJ hs F c hc _ (by positivity)
  apply bounds.unit i hi (F.scale c⁻¹)
  · exact fun x hx => hS (scaled_sites F _ hx)
  · intro ω x
    obtain ⟨h₁,h₂⟩ := scaled_unit_properties F hiJ c hc hF hfix ω x
    exact ⟨h₁,fun _ => h₂⟩

/-- All one-step estimates required in the telescope after the constants are fixed. -/
structure StepData (D : ℕ → LiftStepData n L) (b B : ℕ → ℝ)
    (β q ρ H R Z K Cpred : ℝ) (k : ℕ) (P : ∀ i, (X).Grp i → (X).Grp (i+1) → ℝ)
    (z : ∀ i, (X).Grp i → Ξ → ℝ) : Prop where
  smooth : ∀ i < k, LiftSmoothKernel ((D i).kernel X i)
  major : ∀ i < k, LiftStepMajorized X (g i) i ((D i).kernel X i) ρ H
  range : ∀ i < k, ∀ (ω : Ξ) a b', (X).liftHistoryStep D ω i a b' ≠ 0 →
    (X).liftParentDist (g i) i a.1 b'.1 ≤ Real.log (b i)^18
  edge : ∀ i < k, ∀ (ω : Ξ) A x,
    ‖liftAtSite (((X).liftHistoryStep D ω i - liftPlaneKernel (P i)) *ᵥ A) x‖ ≤
      (K * B k^(-1/2 : ℝ)) * z i x ω *
        ∑ e : EdgeOf ((X).Grp (i+1)),
          (1+((X).per (i+1)).dist (((X).per i).blockOf (g i) ((X).per (i+1)) x)
            e.1)⁻¹^10 * ‖liftSpatialGrad ((X).per (i+1)).step
              (fun y (_ : Unit) => liftAtSite A y) e ()‖
  chord : ∀ i < k, ∀ x, MemLp (z i x) (ENNReal.ofReal (2*q)) ((X).locHistoryLaw g b β J) ∧
    lpNorm (z i x) (ENNReal.ofReal (2*q)) ((X).locHistoryLaw g b β J) ≤ Z
  mass : ∀ i < k, ∀ y : (X).Grp (i+1),
    ∑ z : (X).Grp (i+1), (1+((X).per (i+1)).dist y z)⁻¹^10 ≤ R
  schur : ∀ i < k, Real.sqrt (2*R*((g i).block.card*R)) ≤ Real.sqrt 2 * L * R
  prediction : ∀ i h (hk : i+1+h = k) (F : FutureArray X n J (i+1+h)),
    (∀ ω x, ∀ hj : k ≤ J,
      liftGenerator (F.coeff ω) x (ω ⟨i+1+h,by omega⟩ x) = 0) →
    let M := fun y ω => Bg.spinMatrix (liftGenerator (F.coeff ω) y)
    let E := (X).liftAncestor g (i+1) h
    let e := (X).liftAncestor g i 1
    ∀ hiJ : i ≤ J,
    squareNorm ((X).locHistoryLaw g b β J) q
      (fun x ω => Matrix.toEuclideanLin (M (E (e x)) ω - ∑ y, P i x y • M (E y) ω)
        (ω ⟨i,by omega⟩ x : Amb n)) ≤
      Cpred * B k^(-1/2 : ℝ) * (1+(h+1 : ℕ)) * (L : ℝ)^((h+1 : ℕ)/(2 : ℝ)) *
        squareNorm ((X).locHistoryLaw g b β J) (2*q)
          (fun x ω => liftAtSite (F.coeff ω) x)

theorem horizontal_cost (hL : 0 < L) (hc : (X).IsCompatible g J)
    (D : ℕ → LiftStepData n L) (b B : ℕ → ℝ) (β r m q Cv Ch : ℝ)
    (j k : ℕ) (a : G) (v : ℕ) (w : ℕ → ℕ)
    (bounds : CostBounds (t := t) (φ := φ) (J := J) D b B β r m q Cv Ch j k a v w)
    (ρ H R Z K Cp : ℝ) (P : ∀ i, (X).Grp i → (X).Grp (i+1) → ℝ)
    (z : ∀ i, (X).Grp i → Ξ → ℝ)
    (data : StepData (φ := φ) D b B β q ρ H R Z K Cp k P z)
    (hq : 2 ≤ q) (hCh : 0 ≤ Ch) (hCp : 0 ≤ Cp) (hK : 0 ≤ K) (hR : 0 < R) (hZ : 0 ≤ Z)
    (hBk : 0 < B k) (hk : k ≤ J) (i : ℕ) (hi : i < k)
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (F : FutureArray X n J k)
    (hfix : ∀ ω x, liftGenerator (F.coeff ω) x (ω ⟨k,by omega⟩ x) = 0)
    (hS : (X).pinDescendants g i
        (F.defect D g hk hi (data.smooth i hi)).sites ⊆
      (square (a+((w i : ZMod (t 0)),(w i : ZMod (t 0)))) (L^j-2*w i) : Set G))
    (M : ℝ) (hM : 0 ≤ M)
    (hF : squareNorm ((X).locHistoryLaw g b β J) (2*q) (fun x ω => liftAtSite (F.coeff ω) x) ≤ M) :
    let A := F.defect D g hk hi (data.smooth i hi)
    slowNorm β r (square a (L^j)) (2*m) ((X).pinHatOne D g b i
      (A.horizontal (show i ≤ J by omega)).coeff) (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal ((Ch * Real.sqrt (Fintype.card (Bg.RotPlane n)) *
        (Cp + K * (Real.sqrt 2 * L * R) * Z * Real.sqrt 32)) *
        (L : ℝ)^i * Real.sqrt (B i/β) * B k^(-1/2 : ℝ) *
        (1+(k-i : ℕ)) * (L : ℝ)^((k-i : ℕ)/(2 : ℝ)) * M) := by
  obtain ⟨h,rfl⟩ : ∃ h, k = i+1+h := ⟨k-i-1,by omega⟩
  intro A
  let μ := (X).locHistoryLaw (n := n) g b β J
  have hpred := data.prediction i h rfl F (fun ω x _ => hfix ω x) (by omega)
  have hd := defect_estimate hL hc i h hk D F (data.smooth i hi) μ q
    (Cp * B (i+1+h)^(-1/2 : ℝ) * (1+(h+1 : ℕ)) * (L : ℝ)^((h+1 : ℕ)/(2 : ℝ)))
    (K * B (i+1+h)^(-1/2 : ℝ)) R Z hq (by positivity) (by positivity) hR hZ
    (P i) (z i) (fun x => (data.chord i hi x).1) (fun x => (data.chord i hi x).2)
    (data.mass i hi) (fun ω x => data.edge i hi ω _ x) hpred
  have hl : (i+1+h)-i = h+1 := by omega
  have hlabel := bounds.label i hi (A.horizontal (show i ≤ J by omega))
    (fun x hx => hS ((projection_sites_subset A (by omega)).2 hx))
  refine hlabel.trans (ENNReal.ofReal_le_ofReal ?_)
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hs : (L : ℝ)^((h : ℝ)/2) ≤ (1+(h+1 : ℕ)) * (L : ℝ)^((h+1 : ℕ)/(2 : ℝ)) := by
    refine (Real.rpow_le_rpow_of_exponent_le hLr
      (show (h : ℝ)/2 ≤ (h+1 : ℕ)/(2 : ℝ) by push_cast; linarith)).trans ?_
    exact le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [hl]
  calc
    _ ≤ Ch * (L : ℝ)^i * Real.sqrt (B i/β) *
        (Real.sqrt (Fintype.card (Bg.RotPlane n)) *
          (Cp * B (i+1+h)^(-1/2 : ℝ) * (1+(h+1 : ℕ)) * (L : ℝ)^((h+1 : ℕ)/(2 : ℝ)) +
            K * B (i+1+h)^(-1/2 : ℝ) * Real.sqrt (2*R*((g i).block.card*R)) * Z *
              Real.sqrt 32 * (L : ℝ)^((h : ℝ)/2)) * M) := by
      gcongr
      exact hd.trans (mul_le_mul_of_nonneg_left hF (by positivity))
    _ ≤ Ch * (L : ℝ)^i * Real.sqrt (B i/β) *
        (Real.sqrt (Fintype.card (Bg.RotPlane n)) *
          (Cp * B (i+1+h)^(-1/2 : ℝ) * (1+(h+1 : ℕ)) * (L : ℝ)^((h+1 : ℕ)/(2 : ℝ)) +
            K * B (i+1+h)^(-1/2 : ℝ) * (Real.sqrt 2 * L * R) * Z *
              Real.sqrt 32 * ((1+(h+1 : ℕ)) * (L : ℝ)^((h+1 : ℕ)/(2 : ℝ)))) * M) := by
      gcongr
      exact data.schur i hi
    _ = _ := by ring

theorem core_bound (hL : 2 ≤ L) (hc : (X).IsCompatible g J)
    (D : ℕ → LiftStepData n L) (b B Ag : ℕ → ℝ) (β r m q Cv Ch : ℝ)
    (j k : ℕ) (a : G) (v : ℕ) (w : ℕ → ℕ)
    (bounds : CostBounds (t := t) (φ := φ) (J := J) D b B β r m q Cv Ch j k a v w)
    (ρ H R Z K Cp Sv Sh : ℝ) (P : ∀ i, (X).Grp i → (X).Grp (i+1) → ℝ)
    (z : ∀ i, (X).Grp i → Ξ → ℝ) (data : StepData (φ := φ) D b B β q ρ H R Z K Cp k P z)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hβ : 0 < β) (hm : 1 < m) (hq : 2 ≤ q) (hCv : 0 ≤ Cv) (hCh : 0 ≤ Ch)
    (hH : 0 < H) (hR : 0 < R) (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hCp : 0 ≤ Cp)
    (hSv : 0 ≤ Sv) (hSh : 0 ≤ Sh) (hk : k ≤ J) (hB : ∀ i ≤ k, 1 ≤ B i)
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (F : FutureArray X n J k)
    (hfix : ∀ ω x, liftGenerator (F.coeff ω) x (ω ⟨k,by omega⟩ x) = 0)
    (hF : ∀ ω x, ‖liftAtSite (F.coeff ω) x‖ ≤ B k)
    (hS : (X).pinDescendants g k F.sites ⊆
      (square (a+((v : ZMod (t 0)),(v : ZMod (t 0)))) (L^j-2*v) : Set G))
    (hSv' : ∀ i (hi : i < k), (X).pinDescendants g i
        (F.defect D g hk hi (data.smooth i hi)).sites ⊆
      (square (a+((v : ZMod (t 0)),(v : ZMod (t 0)))) (L^j-2*v) : Set G))
    (hSh' : ∀ i (hi : i < k), (X).pinDescendants g i
        (F.defect D g hk hi (data.smooth i hi)).sites ⊆
      (square (a+((w i : ZMod (t 0)),(w i : ZMod (t 0)))) (L^j-2*w i) : Set G))
    (A : ℝ≥0∞) (hA : A ≠ ∞)
    (hM : squareNorm ((X).locHistoryLaw g b β J) (2*q) (fun x ω => liftAtSite (F.coeff ω) x) ≤
      (L : ℝ)^j/(L : ℝ)^k * A.toReal)
    (hSumV : B k * (∑ l ∈ Finset.range (k+1), Real.sqrt (B l/B k) *
      B l^(-7 : ℝ)) ≤ Sv * B k^(-5 : ℝ))
    (hSumH : (∑ l ∈ Finset.range k, (L : ℝ)^l * Real.sqrt (B l/B k) *
      (1+(k-l : ℕ)) * (L : ℝ)^((k-l : ℕ)/(2 : ℝ))) ≤ Sh*(L : ℝ)^k) :
    slowNorm β r (square a (L^j)) (2*m) (copyHat g b k (fun a ω => F.coeff ω a))
      (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (max ((max 1 (2*H)*Cv)*Sv)
        ((Ch * Real.sqrt (Fintype.card (Bg.RotPlane n)) *
          (Cp + K * (Real.sqrt 2 * L * R) * Z * Real.sqrt 32))*Sh) *
          (L : ℝ)^j * Real.sqrt (B k/β)) *
        (ENNReal.ofReal (B k^(-1/2 : ℝ)) * A + ENNReal.ofReal (B k^(-5 : ℝ))) := by
  let Cv' := max 1 (2*H)*Cv
  let Ch' := Ch * Real.sqrt (Fintype.card (Bg.RotPlane n)) *
        (Cp + K * (Real.sqrt 2 * L * R) * Z * Real.sqrt 32)
  have hBk : 0 < B k := zero_lt_one.trans_le (hB k le_rfl)
  have hCv' : 0 ≤ Cv' := by dsimp [Cv']; positivity
  have hCh' : 0 ≤ Ch' := by dsimp [Ch']; positivity
  refine final_sum D g b Ag hn hreg β r (2*m) (by linarith) _ hk data.smooth F B A hA
    Cv' Ch' Sv Sh hCv' hCh' hSv hSh hβ hB ?_ ?_ ?_ hSumV hSumH
  · refine (vertical_cost D b B Ag hn hreg β r m q Cv Ch j k a v w bounds k le_rfl hk
      data.smooth F (B k) hBk hCv hBk hF hfix hS).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [Cv']
    have hm' : 1 ≤ max 1 (2*H) := le_max_left _ _
    calc
      _ = 1 * (Cv * B k * (L : ℝ)^j * Real.sqrt (B k/β) * B k^(-7 : ℝ)) := by ring
      _ ≤ max 1 (2*H) * (Cv * B k * (L : ℝ)^j * Real.sqrt (B k/β) * B k^(-7 : ℝ)) :=
        mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = _ := by ring
  · intro l
    let A' := F.defect D g hk l.isLt (data.smooth l l.isLt)
    let V := A'.vertical (l.isLt.le.trans hk)
    have hV ω x := vertical_properties (ω ⟨l,by omega⟩) (A'.coeff ω) x
    have hlen ω x : ‖liftAtSite (V.coeff ω) x‖ ≤ 2*H*B k := by
      refine (hV ω x).2.trans ?_
      rw [FutureArray.defect_eq]
      exact defect_bound (by omega) hc l.isLt hk D F ρ H (B k) hBk.le
        (data.major l l.isLt) hF ω x
    have hS' : (X).pinDescendants g l V.sites ⊆
        (square (a+((v : ZMod (t 0)),(v : ZMod (t 0)))) (L^j-2*v) : Set G) :=
      fun x hx => hSv' l l.isLt ((projection_sites_subset A' (by omega)).1 hx)
    refine (vertical_cost D b B Ag hn hreg β r m q Cv Ch j k a v w bounds l l.isLt.le
      (l.isLt.le.trans hk) (fun i hi => data.smooth i (hi.trans l.isLt))
      V (2*H*B k) (by positivity) hCv (zero_lt_one.trans_le (hB l l.isLt.le)) hlen
      (fun ω x => (hV ω x).1) hS').trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [Cv']
    calc
      _ = (2*H) * (Cv * B k * (L : ℝ)^j * Real.sqrt (B l/β) * B l^(-7 : ℝ)) := by ring
      _ ≤ max 1 (2*H) * (Cv * B k * (L : ℝ)^j * Real.sqrt (B l/β) * B l^(-7 : ℝ)) := by
        have hb : 0 < B l := zero_lt_one.trans_le (hB l l.isLt.le)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  · intro l
    exact horizontal_cost (by omega) hc D b B β r m q Cv Ch j k a v w bounds
      ρ H R Z K Cp P z data hq hCh hCp hK hR hZ hBk hk l l.isLt F hfix
      (hSh' l l.isLt) _ (by positivity) hM

end SigmaModel.CostFixedRotation
