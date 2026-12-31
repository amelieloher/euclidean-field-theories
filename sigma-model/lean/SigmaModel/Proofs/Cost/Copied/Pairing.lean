module

public import SigmaModel.Proofs.Cost.Copied.Adjunction
public import SigmaModel.Proofs.Cost.Copied.Scales

/-! Individual label pairings in the proof of CostCopiedBound, L4940–L4947. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.CostCopied
open FormCalc

variable {n L J : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ω" => Config G n

/-- The one-label estimate specialized to a level and a test square. -/
@[expose] def OneLabelsAt {J : ℕ} (R : PinRun n L) (B : ℕ → ℝ) (j i : ℕ) (a : G)
    (r m q C Csupp : ℝ) : Prop :=
  let Q := square a (L ^ j)
  let w := ⌈Csupp * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18⌉₊
  let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
  let μ := (X).locHistoryLaw (n := n) R.grid R.strength R.beta J
  let ν := torusLaw R.beta (t 0) (t 0) n
  let Λ := LiftLabel ((X).Grp i) n
  ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → (X).LocHistory J n → ℝ),
      (∀ α, (X).IsLocFuture i (F α) ∧ MemLp (F α) (ENNReal.ofReal q) μ) →
      (∀ α st, F α st ≠ 0 →
        (X).pinDescendants R.grid i {α.1} ⊆ (innerSquare : Set G)) →
    ∀ (V : Ω → Idx G n 1 → ℝ) (dV : Ω → Idx G n 2 → ℝ),
      Measurable V → Measurable dV →
      (∀ᵐ η ∂ν, IsClass (boxCls R.beta Q V η) (boxArr Q V η) ∧
        IsClass (boxCls R.beta Q dV η) (boxArr Q dV η) ∧
        WithLp.toLp 2 (boxCls R.beta Q V η, boxCls R.beta Q dV η) ∈
          extGraph ℝ (condLaw R.beta Q η) (fun _ => r / Real.sqrt R.beta) 1) →
      costOneTestNorm R.beta Q V dV ≤ 1 →
      |costBoxPairing R.beta Q v ((X).pinHatOne R.lift R.grid R.strength i
        (fun st α => F α st)) V| ≤
        C * (L : ℝ) ^ i * Real.sqrt (B i / R.beta) * Bg.MixedNorm.squareNorm μ q F

/-- The two-label estimate specialized to a level and a test square. -/
@[expose] def TwoLabelsAt {J : ℕ} (R : PinRun n L) (B : ℕ → ℝ) (j i : ℕ) (a : G)
    (r m q C Csupp Cstar : ℝ) : Prop :=
  let Q := square a (L ^ j)
  let w := ⌈Csupp * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18⌉₊
  let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
  let μ := (X).locHistoryLaw (n := n) R.grid R.strength R.beta J
  let ν := torusLaw R.beta (t 0) (t 0) n
  let Λ := LiftLabel ((X).Grp i) n
  ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → Λ → (X).LocHistory J n → ℝ),
      (∀ α α' st, F α α' st = -F α' α st) →
      (∀ α α', (X).IsLocFuture i (F α α') ∧ MemLp (F α α') (ENNReal.ofReal q) μ) →
      (∀ α α' st, F α α' st ≠ 0 →
        (X).pinDescendants R.grid i {α.1, α'.1} ⊆ (innerSquare : Set G)) →
    ∀ (V : Ω → Idx G n 2 → ℝ),
      Measurable V → (∀ᵐ η ∂ν, IsClass (boxCls R.beta Q V η) (boxArr Q V η)) →
      (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt R.beta) (boxCls R.beta Q V η) ∂ν) ≤ 1 →
      |costBoxPairing R.beta Q v ((X).pinHatTwo R.lift R.grid R.strength i
        (fun st => Matrix.of fun α α' => F α α' st)) V| ≤
        C * ((L : ℝ) ^ i) ^ 2 * (B i / R.beta) * B i ^ Cstar * pairNorm μ q F

/-- The two finite-order label estimates and scalar primitive moments give the copied bound. -/
theorem bound_of_primitive (hAdj : CostCopiedAdjoint.Stmt)
    (R : PinRun n L) (B : ℕ → ℝ) (k : Fin (J + 1))
    (F : (X).LocHistory J n → LiftLabel ((X).Grp k) n → ℝ)
    (S : Set ((X).Grp k)) (hF : PinStart X k S F)
    (hReady : PinFibreReady R k F)
    (hError : ∀ i : Fin J, i.val < k.val → (X).IsLocFuture i.val (R.error X k F i))
    (hId : PinConditionalIdentity R k F)
    (j : ℕ) (a : G) (r m q C1 C2 Cs1 Cs2 Cs Cr Cp Ce Dsum : ℝ)
    (hL : 2 ≤ L) (hβ : 0 < R.beta) (hr : 0 < r) (hm : 1 < m)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCp : 0 ≤ Cp) (hCe : 0 ≤ Ce)
    (hB : ∀ i ≤ k.val, 1 ≤ B i)
    (hRange : PinRangeAt R X B k F S Cr)
    (hBounds : PinBoundsAt R X B k F q 10 Cp Ce j)
    (hFits : PinFits R X k F (square a (L ^ j)))
    (hOne : ∀ i < k.val, OneLabelsAt (J := J) R B j i a r m q C1 Cs1)
    (hTwo : ∀ i < k.val, TwoLabelsAt (J := J) R B j i a r m q C2 Cs2 Cs)
    (hNear : ∀ C' ∈ ({Cs1, Cs2} : Set ℝ), ∀ i < k.val,
      let w := ⌈C' * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18⌉₊
      (X).pinNear R.grid k S (Cr * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30) ⊆
        (square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w) : Set G))
    (hSum : (∑ l ∈ Finset.range k.val,
        ((L : ℝ) ^ l * B l ^ Cs * (1 + Real.log (B l)) ^ 30 /
          (r * Real.sqrt (B k)) * (B l / B k) ^ Cp +
          Real.sqrt (B l / B k) * B l ^ (-10 : ℝ))) ≤ Dsum * B k ^ (-7 : ℝ)) :
    slowNorm R.beta r (square a (L ^ j)) (2 * m)
        ((X).pinHatOne R.lift R.grid R.strength k F) (torusLaw R.beta (t 0) (t 0) n) ≤
      ENNReal.ofReal
        (max (C1 * Real.sqrt (Fintype.card (Bg.RotPlane n)) * Ce) (C2 * Cp) * Dsum *
          (L : ℝ) ^ j * Real.sqrt (B k / R.beta) * B k ^ (-7 : ℝ)) := by
  classical
  let C1' := C1 * Real.sqrt (Fintype.card (Bg.RotPlane n)) * Ce
  let C2' := C2 * Cp
  have hC1' : 0 ≤ C1' := by dsimp [C1']; positivity
  have hC2' : 0 ≤ C2' := by dsimp [C2']; positivity
  let aB (i : Fin J) := if i.val < k.val then
    C2' * ((L : ℝ) ^ i.val) ^ 2 * (B i / R.beta) * B i ^ Cs *
      ((L : ℝ) ^ j / (L : ℝ) ^ i.val * (1 + Real.log (B i)) ^ 30 / B i *
        (B i / B k) ^ Cp) else 0
  let bB (i : Fin J) := if i.val < k.val then
    C1' * ((L : ℝ) ^ i.val * Real.sqrt (B i / R.beta)) *
      ((L : ℝ) ^ j / (L : ℝ) ^ i.val * B i ^ (-10 : ℝ)) else 0
  have hAB (i : Fin J) : 0 ≤ aB i ∧ 0 ≤ bB i := by
    by_cases hi : i.val < k.val
    · have hb : 0 < B i := zero_lt_one.trans_le (hB i hi.le)
      have hb' : 0 < B k := zero_lt_one.trans_le (hB k le_rfl)
      simp only [aB, bB, hi, ite_true]
      constructor <;> positivity
    · simp [aB, bB, hi]
  refine (primitive_adjoint hAdj R k F S hF hReady hError hId _ hFits r m hβ hr hm
    aB bB hAB ?_).trans ?_
  · intro v hv V dV hV hdV hG hNorm hEnergy i hi
    obtain ⟨hT, hE, hTnorm, hEnorm⟩ := hBounds i hi
    have hc := hReady.2.2.2.2.2.2.2 i hi
    let f (α : LiftLabel ((X).Grp i) n) (ω : (X).LocHistory J n) := R.error X k F i ω α
    let g (α α' : LiftLabel ((X).Grp i) n) (ω : (X).LocHistory J n) := R.tensor X k F i ω α α'
    have hF' α : (X).IsLocFuture i.val (f α) ∧
        MemLp (f α) (ENNReal.ofReal q) ((X).locHistoryLaw R.grid R.strength R.beta J) :=
      ⟨future_eval _ (hError i hi) α, by simpa [f, PinRun.law] using hE α⟩
    have hG' α α' : (X).IsLocFuture i.val (g α α') ∧
        MemLp (g α α') (ENNReal.ofReal q) ((X).locHistoryLaw R.grid R.strength R.beta J) :=
      ⟨⟨(measurable_pi_apply α').comp ((measurable_pi_apply α).comp hc.1.1),
        fun _ _ h => congrFun (congrFun (hc.1.2 h) α) α'⟩,
        by simpa [g, PinRun.law] using hT α α'⟩
    have hu₁ := hOne i hi v hv f hF' (fun α ω hne =>
      (error_descendants X R B k F S Cr hRange i hi α ω hne).trans
        (hNear Cs1 (by simp) i hi)) V dV hV hdV hG hNorm
    have hu₂ := hTwo i hi v hv g (fun α α' ω => hc.2.1 ω α α') hG' (fun α α' ω hne =>
      (tensor_descendants X R B k F S Cr hRange i hi α α' ω hne).trans
        (hNear Cs2 (by simp) i hi)) dV hdV (hG.mono fun _ h => h.2.1) hEnergy
    have hbn : 0 < B i := zero_lt_one.trans_le (hB i hi.le)
    have hbkn : 0 < B k := zero_lt_one.trans_le (hB k le_rfl)
    have he := squareNorm_labels (R.law X J) q (R.error X k F i) hE
    constructor
    · refine hu₂.trans ?_
      simp only [aB, hi, ite_true, C2']
      have hTnorm' : pairNorm ((X).locHistoryLaw R.grid R.strength R.beta J) q g ≤
          Cp * ((L : ℝ) ^ j / (L : ℝ) ^ i.val) * (1 + Real.log (B i)) ^ 30 /
              B i * (B i / B k) ^ Cp := by simpa [PinRun.law, g] using hTnorm
      calc
        _ ≤ C2 * ((L : ℝ) ^ i.val) ^ 2 * (B i / R.beta) * B i ^ Cs *
            (Cp * ((L : ℝ) ^ j / (L : ℝ) ^ i.val) * (1 + Real.log (B i)) ^ 30 /
              B i * (B i / B k) ^ Cp) := by gcongr
        _ = _ := by ring
    · refine hu₁.trans ?_
      simp only [bB, hi, ite_true, C1']
      have hEnorm' : Bg.MixedNorm.squareNorm ((X).locHistoryLaw R.grid R.strength R.beta J)
          q f ≤ Real.sqrt (Fintype.card (Bg.RotPlane n)) *
            (Ce * ((L : ℝ) ^ j / (L : ℝ) ^ i.val) * B i ^ (-10 : ℝ)) := by
        simpa [PinRun.law, f] using he.trans (mul_le_mul_of_nonneg_left hEnorm (by positivity))
      calc
        _ ≤ C1 * (L : ℝ) ^ i.val * Real.sqrt (B i / R.beta) *
            (Real.sqrt (Fintype.card (Bg.RotPlane n)) *
              (Ce * ((L : ℝ) ^ j / (L : ℝ) ^ i.val) * B i ^ (-10 : ℝ))) := by gcongr
        _ = _ := by ring
  · apply ENNReal.ofReal_le_ofReal
    exact sum_budget hL hβ hr (show k.val ≤ J by omega) hC1' hB hSum

end SigmaModel.CostCopied
