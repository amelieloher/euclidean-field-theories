module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Source.ChainIncrement
import Phi44.Proofs.S1314.Source.ChainTelescope
import Phi44.Proofs.S1314.Source.InitialPairing
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.Testing.Transfer
import Phi44.Proofs.S12.Testing.Calculus

/-! The finite chain telescope in (e.pairing), lines 4585–4602. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Source

open TwoGrad S12Testing

private theorem scale_pow {b : ℝ} (hb : 0 < b) (i n : ℕ) (s : ℝ) :
    b ^ s * b ^ (i + n) = b ^ i * b ^ (s + (n : ℝ)) := by
  rw [pow_add, ← Real.rpow_natCast b n]
  calc
    _ = b ^ i * (b ^ s * b ^ (n : ℝ)) := by ring
    _ = _ := by rw [Real.rpow_add hb]

private theorem paired_increment_rate {b κ q L C D K g w v : ℝ}
    (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hq : 0 ≤ q) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (_hD : 0 ≤ D) (hK : 0 ≤ K) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (hv : v ≤ C * (L * b ^ q) * w) (hf : D ≤ C * (L * b ^ q) * w) :
    K * g * (b ^ (-(1 + 4 * κ) * q) * v + b ^ (-(1 - κ) * q) * D) ≤
      K * g * L * w * (2 * C) * b ^ (κ * q) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have h₁ : b ^ (-(1 + 4 * κ) * q) * b ^ q ≤ b ^ (κ * q) := by
    rw [← Real.rpow_add hb₀]
    exact Real.rpow_le_rpow_of_exponent_le hb (by nlinarith only [mul_nonneg hκ hq])
  have h₂ : b ^ (-(1 - κ) * q) * b ^ q = b ^ (κ * q) := by
    rw [← Real.rpow_add hb₀]
    congr 1
    ring
  calc
    _ ≤ K * g * (b ^ (-(1 + 4 * κ) * q) * (C * (L * b ^ q) * w) +
        b ^ (-(1 - κ) * q) * (C * (L * b ^ q) * w)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hb₀.le _))
        (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hb₀.le _))) (by positivity)
    _ = K * g * (C * L * w * (b ^ (-(1 + 4 * κ) * q) * b ^ q) + C * L * w * b ^ (κ * q)) := by
      rw [← h₂]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left h₁ (by positivity)) _) (by positivity)).trans_eq (by ring)

/-- Sum the response pairings from the spins through the cutoff.
The inputs are the integrated forward and reverse norm bounds of
(T2) and the one-level remainder estimate. -/
public theorem remainder_telescope (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    {κ C K gi s : ℝ} (hb : 1 < (b : ℝ)) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hgi : 0 ≤ gi) (hs : 0 ≤ s)
    (i q : ℕ) (hcut : i + q ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν (n : ℕ) : Measure (TorusField (Ch.side n)) := Ch.extLaw (n + 1)
    let ℓ (n : ℕ) := (b : ℝ) ^ n
    ∀ (W u : TorusField (Ch.side 0) → ℂ) (v : TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ),
      MemLp W 2 μ → IsWeakGrad μ u v →
      let w := Real.sqrt (sqNormField μ v).toReal
      let p := Real.sqrt (sqNorm μ u).toReal
      let un (n : ℕ) (hn : n ≤ M) := Ch.spinsTo n hn u
      (s * Real.sqrt (sqNorm μ W).toReal ≤ K * gi) →
      (∀ (n : ℕ) (hn : n ≤ M),
        IsWeakGrad (ν n) (un n hn) (classicalGrad (un n hn)) ∧
          Real.sqrt (sqNormField (ν n) (classicalGrad (un n hn))).toReal ≤ (C / 4) * ℓ n * w) →
      (let e := show 0 + (i + 1) ≤ Ch.M + 1 by change 0 + (i + 1) ≤ M + 1; omega
       let F₀ := Ch.condExpDown 0 (i + 1) e (Ch.condExpUp 0 (i + 1) e u)
       Real.sqrt (sqNorm μ (fun φ => u φ - F₀ φ)).toReal ≤ C * ℓ i * w) →
      (∀ (n : ℕ) (hn : n + 1 ≤ M),
        let e := show n + 1 + 1 ≤ Ch.M + 1 by change n + 1 + 1 ≤ M + 1; omega
        let F := Ch.condExpDown (n + 1) 1 e (un (n + 1) hn)
        Real.sqrt (sqNorm (ν n) (fun φ => un n (by omega) φ - F φ)).toReal ≤ C * ℓ n * w) →
      (∀ (n : ℕ) (hn : n ≤ M), i ≤ n →
        ∀ {f : TorusField (Ch.side n) → ℂ} {V : TorusField (Ch.side n) → TorusSite (Ch.side n) → ℂ},
          IsWeakGrad (ν n) f V →
          s * ‖l2Inner (ν n) f (Ch.spinsTo n hn W)‖ ≤ K * gi *
            ((b : ℝ) ^ (-(1 + 4 * κ) * ((n : ℝ) - i)) * Real.sqrt (sqNormField (ν n) V).toReal +
              (b : ℝ) ^ (-(1 - κ) * ((n : ℝ) - i)) * Real.sqrt (sqNorm (ν n) f).toReal)) →
      s * ‖l2Inner μ W u‖ ≤
        (2 + ((b : ℝ) ^ κ - 1)⁻¹) * (K * gi * ℓ i * w * (2 * C)) * (b : ℝ) ^ (κ * (q : ℝ)) +
          K * gi * (b : ℝ) ^ (-(1 - κ) * (q : ℝ)) * p := by
  intro Ch μ ν ℓ W u v hW hu w p un hWrate hReverse hFirst hVar hLevel
  let A := K * gi * ℓ i * w * (2 * C)
  let E := K * gi * (b : ℝ) ^ (-(1 - κ) * (q : ℝ)) * p
  let P (r : ℕ) := if h : i + r ≤ M then
    (s : ℂ) * l2Inner (ν (i + r)) (Ch.spinsTo (i + r) h W) (un (i + r) h) else 0
  have hp (r : ℕ) (h : i + r ≤ M) :
      P r = (s : ℂ) * l2Inner (ν (i + r)) (Ch.spinsTo (i + r) h W) (un (i + r) h) :=
    dite_eq_left h
  have hi : i ≤ M := by omega
  have hbn : (0 : ℝ) < b := zero_lt_one.trans hb
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hC4 : 0 ≤ C / 4 := by positivity
  have hKgi : 0 ≤ K * gi := mul_nonneg hK hgi
  have hInit : ‖(s : ℂ) * l2Inner μ W u - P 0‖ ≤ A := by
    obtain ⟨hError, hPair⟩ := initial_prediction_pairing hD hCons (b := b) (Q := Q) (M := M)
      (mass := mass) hg i hi W u hW hu.1
    have hp₀ : P 0 = (s : ℂ) * l2Inner (ν i) (Ch.spinsTo i hi W) (un i hi) := hp 0 hi
    rw [hp₀, ← mul_sub, hPair, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    rw [scalar_pairing_eq hW hError]
    have hprod := norm_inner_le_norm (𝕜 := ℂ) (hW.toLp W) (hError.toLp _)
    rw [← scalar_norm_eq hW, ← scalar_norm_eq hError] at hprod
    refine (mul_le_mul_of_nonneg_left hprod hs).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul hWrate hFirst (Real.sqrt_nonneg _) hKgi).trans ?_
    dsimp only [A]
    nlinarith only [mul_nonneg (mul_nonneg hKgi (pow_nonneg hbn.le i)) (mul_nonneg hw hC)]
  have hStep (r : ℕ) (hr : r < q) : ‖P r - P (r + 1)‖ ≤ A * (b : ℝ) ^ (κ * (r : ℝ)) := by
    let n := i + r
    have hn' : n + 1 ≤ M := by dsimp only [n]; omega
    have hn : n ≤ M := Nat.le_of_succ_le hn'
    let e := show n + 1 + 1 ≤ Ch.M + 1 by change n + 1 + 1 ≤ M + 1; omega
    let f (φ : TorusField (Ch.side n)) := un n hn φ - Ch.condExpDown (n + 1) 1 e (un (n + 1) hn') φ
    obtain ⟨hv, hvb⟩ := hReverse n hn
    obtain ⟨hv', hvb'⟩ := hReverse (n + 1) hn'
    obtain ⟨V, hF, hV⟩ := prediction_chain_increment hD hCons hLift (b := b) (Q := Q) (M := M)
      (mass := mass) hg ho n hn' u _ _ hv hv'
    have hF' : IsWeakGrad (ν n) f V := hF
    have hV' : Real.sqrt (sqNormField (ν n) V).toReal ≤ C * ℓ n * w := by
      refine hV.trans ?_
      have hnext : (b : ℝ)⁻¹ * ((C / 4) * ℓ (n + 1) * w) = (C / 4) * ℓ n * w := by
        dsimp only [ℓ]
        rw [pow_succ]
        field_simp [hbn.ne']
      rw [← hnext] at hvb
      have hh := add_le_add hvb (mul_le_mul_of_nonneg_left hvb' (inv_nonneg.mpr hbn.le))
      refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq ?_
      rw [hnext]
      ring
    have hP (r₀ : ℕ) (h₀ : i + r₀ ≤ M) :
        MemLp (Ch.spinsTo (i + r₀) h₀ W) 2 (ν (i + r₀)) :=
      spinsTo_memLp hD hCons (b := b) (Q := Q) (M := M) (mass := mass) hg (i + r₀) h₀ hW
    have hh : l2Inner (ν n) (Ch.spinsTo n hn W) (un n hn) -
        l2Inner (ν (n + 1)) (Ch.spinsTo (n + 1) hn' W) (un (n + 1) hn') =
        l2Inner (ν n) (Ch.spinsTo n hn W) f :=
      prediction_chain_pairing_step hD hCons (b := b) (Q := Q) (M := M) (mass := mass)
        hg n hn' W u (hP r hn) hv.1
    have hp₁ : P (r + 1) = (s : ℂ) * l2Inner (ν (n + 1)) (Ch.spinsTo (n + 1) hn' W) (un (n + 1) hn') :=
      hp (r + 1) hn'
    have hp₀ : P r = (s : ℂ) * l2Inner (ν n) (Ch.spinsTo n hn W) (un n hn) := hp r hn
    rw [hp₀, hp₁, ← mul_sub, hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
      scalar_symm (Ch.spinsTo n hn W) f, Complex.norm_conj]
    have hR : (n : ℝ) - i = (r : ℝ) := by dsimp only [n]; rw [Nat.cast_add]; ring
    have h := hLevel n hn (Nat.le_add_right i r) hF'
    rw [hR] at h
    have hℓn : ℓ n = ℓ i * (b : ℝ) ^ (r : ℝ) := by dsimp only [ℓ, n]; rw [Real.rpow_natCast, pow_add]
    rw [hℓn] at hV'
    have hFr := hVar n hn'
    rw [hℓn] at hFr
    exact h.trans (paired_increment_rate hb.le hκ.le (Nat.cast_nonneg _) (pow_nonneg hbn.le _)
      hC (Real.sqrt_nonneg _) hK hgi hw hV' hFr)
  have hLast : ‖P q‖ ≤ A + E := by
    let n := i + q
    have hn : n ≤ M := hcut
    rw [hp q hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
      scalar_symm (Ch.spinsTo n hn W) (un n hn), Complex.norm_conj]
    obtain ⟨hv, hvb⟩ := hReverse n hn
    have hf := Real.sqrt_le_sqrt (ENNReal.toReal_mono (scalar_sqNorm_ne_top hu.1)
      (spinsTo_sqNorm_le hD hCons (b := b) (Q := Q) (M := M) (mass := mass) hg n hn u hu.1))
    have h := hLevel n hn (Nat.le_add_right i q) hv
    have hR : (n : ℝ) - i = (q : ℝ) := by dsimp only [n]; rw [Nat.cast_add]; ring
    rw [hR] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hvb (Real.rpow_nonneg hbn.le _))
      (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hbn.le _))) hKgi).trans ?_)
    have hpow : (b : ℝ) ^ (-(1 + 4 * κ) * (q : ℝ)) * ℓ n ≤ ℓ i := by
      change _ * (b : ℝ) ^ (i + q) ≤ (b : ℝ) ^ i
      rw [scale_pow hbn]
      have hRpow : (b : ℝ) ^ (-(1 + 4 * κ) * (q : ℝ) + q) ≤ 1 := by
        calc
          _ ≤ (b : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb.le
            (by nlinarith only [mul_nonneg hκ.le (Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
          _ = _ := Real.rpow_zero _
      exact (mul_le_mul_of_nonneg_left hRpow (pow_nonneg hbn.le i)).trans_eq (mul_one _)
    have hC' : C / 4 ≤ 2 * C := by linarith only [hC]
    have hh := mul_le_mul hC' hpow (by dsimp only [ℓ]; positivity) (by positivity : 0 ≤ 2 * C)
    dsimp only [A, E, p]
    rw [mul_add]
    refine add_le_add ?_ (show K * gi * ((b : ℝ) ^ (-(1 - κ) * (q : ℝ)) * Real.sqrt (sqNorm μ u).toReal) ≤
      K * gi * (b : ℝ) ^ (-(1 - κ) * (q : ℝ)) * Real.sqrt (sqNorm μ u).toReal from le_of_eq (by ring))
    calc
      _ = K * gi * ((C / 4) * ((b : ℝ) ^ (-(1 + 4 * κ) * (q : ℝ)) * ℓ n)) * w := by ring
      _ ≤ K * gi * (2 * C * ℓ i) * w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hKgi) hw
      _ = _ := by ring
  have hTotal := remainder_telescope_bound hb hκ (show 0 ≤ A from by dsimp [A, ℓ]; positivity)
    P ((s : ℂ) * l2Inner μ W u) q hInit hStep hLast
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, A, E] using hTotal

end Phi44.Proofs.Source
