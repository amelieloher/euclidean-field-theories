module

public import YMFlow.M3.Proofs.TwoVertices.Line
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.Taylor.Taylor22

/-!
# l.twovertices, helper: uniform constants, crude bounds, the transports of the slots

The constants of finitely many families of a size can be taken uniform (`sizeFun_uniform`, used for the finitely many
realised types `sType`); real powers of numbers `≥ 1` are at most natural powers; the crude bound of a line (third
clause of `TKer.HasSize`); `|kU(x₀ + u, x₀)| ≤ (|x₀| + |u|)|u|`, so the raw coefficients of a vertex at the cell
point `x₀` are at most `KV·C(1 + K(|x₀| + d)d)^j e^{-cd}`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-! ## Real powers -/

theorem logpow_mono {R C C' : ℝ} (hR : 2 ≤ R) (h : C ≤ C') : (1 + Real.log R) ^ C ≤ (1 + Real.log R) ^ C' :=
  Real.rpow_le_rpow_of_exponent_le (Lib.Taylor.one_le_one_add_log hR) h

theorem logpow_nonneg (R C : ℝ) (hR : 2 ≤ R) : 0 ≤ (1 + Real.log R) ^ C :=
  Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _

theorem rpow_le_natpow {x C : ℝ} (hx : 1 ≤ x) : x ^ C ≤ x ^ (⌈max C 0⌉₊) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx ((le_max_left C 0).trans (Nat.le_ceil _))

/-! ## Uniform constants -/

/-- **Uniform constants** for finitely many families of a size. -/
theorem sizeFun_uniform {ι : Type*} {s : Set ι} (hs : s.Finite) {F : ι → ℝ → Fin 3 → (Dir → ℝ) → ℝ}
    {Sz : ℝ → ℝ} (h : ∀ i ∈ s, HasSizeFun (F i) Sz) : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ i ∈ s, ∀ R : ℝ, 2 ≤ R →
      ∀ (j : Fin 3) (x : Dir → ℝ), R / 4 ≤ enorm4 x → enorm4 x ≤ 4 * R →
        ContDiffAt ℝ ∞ (F i R j) x ∧ ∀ q : ℕ, q ≤ 2 →
          ‖iteratedFDeriv ℝ q (F i R j) x‖ ≤ M * Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C := by
  classical
  choose C Cq hC using fun i (hi : i ∈ s) => (h i hi).2
  haveI : Finite s := hs.to_subtype
  obtain ⟨C', hC'⟩ := (Set.finite_range (fun i : s => max (C i.1 i.2) 0)).bddAbove
  obtain ⟨M', hM'⟩ := (Set.finite_range (fun i : s => |Cq i.1 i.2 0| + |Cq i.1 i.2 1| + |Cq i.1 i.2 2|)).bddAbove
  have hC0 : ∀ i (hi : i ∈ s), C i hi ≤ max C' 0 :=
    fun i hi => (le_max_left _ _).trans ((hC' ⟨⟨i, hi⟩, rfl⟩).trans (le_max_left _ _))
  have hM0 : ∀ i (hi : i ∈ s), ∀ q : ℕ, q ≤ 2 → Cq i hi q ≤ max M' 0 := by
    intro i hi q hq
    have h1 := hM' ⟨⟨i, hi⟩, rfl⟩
    have h2 : Cq i hi q ≤ |Cq i hi 0| + |Cq i hi 1| + |Cq i hi 2| := by
      interval_cases q <;>
        linarith [le_abs_self (Cq i hi 0), le_abs_self (Cq i hi 1), le_abs_self (Cq i hi 2),
          abs_nonneg (Cq i hi 0), abs_nonneg (Cq i hi 1), abs_nonneg (Cq i hi 2)]
    exact h2.trans (h1.trans (le_max_left _ _))
  refine ⟨max C' 0, max M' 0, le_max_right _ _, le_max_right _ _, fun i hi R hR j x hx1 hx2 => ?_⟩
  obtain ⟨hd, hb⟩ := hC i hi R hR j x hx1 hx2
  refine ⟨hd, fun q hq => (hb q).trans ?_⟩
  have hS := (h i hi).1 R hR
  have hR0 : 0 < R := by linarith
  have hx : 0 ≤ Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) := by positivity
  have hl := logpow_mono (R := R) hR (hC0 i hi)
  calc Cq i hi q * Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C i hi
      = Cq i hi q * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) * (1 + Real.log R) ^ C i hi := by ring
    _ ≤ max M' 0 * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) * (1 + Real.log R) ^ max C' 0 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hM0 i hi q hq) hx) hl (logpow_nonneg _ _ hR)
          (mul_nonneg (le_max_right _ _) hx)
    _ = _ := by ring

/-! ## Crude bound of a line -/

theorem abs_kU_le (m m' : Dir → ℝ) : |Lib.Misc.kU m m'| ≤ (enorm4 m + enorm4 m') ^ 2 := by
  have a0 : |m 0 + m' 0| ≤ enorm4 m + enorm4 m' :=
    (abs_add_le _ _).trans (add_le_add (Lib.Misc.abs_le_enorm4 m 0) (Lib.Misc.abs_le_enorm4 m' 0))
  have a1 : |m' 1 - m 1| ≤ enorm4 m + enorm4 m' := (abs_sub _ _).trans (by
    have := add_le_add (Lib.Misc.abs_le_enorm4 m' 1) (Lib.Misc.abs_le_enorm4 m 1); linarith)
  have e : Lib.Misc.kU m m' = (1 / 2 : ℝ) * ((m 0 + m' 0) * (m' 1 - m 1)) := by simp only [Lib.Misc.kU]; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := abs_mul_le_of a0 a1
  have : 0 ≤ (enorm4 m + enorm4 m') := add_nonneg (Lib.Misc.enorm4_nonneg _) (Lib.Misc.enorm4_nonneg _)
  nlinarith

/-- **The crude bound of a line.** -/
theorem line_crude (X : Lie N) {L : ℝ → TKer N JSite JSite} {Sz : ℝ → ℝ}
    (hL : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L Sz) :
    ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ ∀ R : ℝ, 2 ≤ R → ∀ (n : Fin 3) (s s' : JSite) (α β : LieIdx N),
      |L R n s s' α β| ≤ K * Sz R *
        (R + enorm4 ((jointSiteSites b).pos s) + enorm4 ((jointSiteSites b).pos s')) ^ P := by
  obtain ⟨hSz, -, Cc, hCc⟩ := hL
  set P₀ := ⌈max Cc 0⌉₊
  refine ⟨3 * Fintype.card (LieIdx N) * BX X * max Cc 0, P₀ + 4,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (BX_pos X).le) (le_max_right _ _),
    fun R hR n s s' α β => ?_⟩
  set m := (jointSiteSites b).pos s
  set m' := (jointSiteSites b).pos s'
  set Y := R + enorm4 m + enorm4 m'
  have hY : 1 ≤ Y := by have := Lib.Misc.enorm4_nonneg m; have := Lib.Misc.enorm4_nonneg m'; linarith
  have hS := hSz R hR
  have hF : ∀ (j : ℕ) (γ : LieIdx N), j ≤ 2 →
      |taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' γ β)| ≤
        max Cc 0 * Sz R * Y ^ P₀ := by
    intro j γ hj
    have h1 := hCc R hR ⟨j, by omega⟩ s s' γ β
    have h2 : R + enorm4 (m - m') ≤ Y := by have := enorm4_sub_le m m'; linarith
    have h3 : (R + enorm4 (m - m')) ^ Cc ≤ Y ^ P₀ := by
      have h4 : 1 ≤ R + enorm4 (m - m') := by have := Lib.Misc.enorm4_nonneg (m - m'); linarith
      refine (rpow_le_natpow h4).trans (pow_le_pow_left₀ (by linarith) h2 _)
    calc _ ≤ Cc * Sz R * (R + enorm4 (m - m')) ^ Cc := h1
      _ ≤ max Cc 0 * Sz R * (R + enorm4 (m - m')) ^ Cc := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hS) ?_
          exact Real.rpow_nonneg (by have := Lib.Misc.enorm4_nonneg (m - m'); linarith) _
      _ ≤ max Cc 0 * Sz R * Y ^ P₀ := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_max_right _ _) hS)
  rw [raw_line X (jointSiteSites b) (jointSiteSites b) (L R) n s s' α β]
  unfold lineModel
  have hκ : |Lib.Misc.kU m m'| ≤ Y ^ 2 := (abs_kU_le m m').trans
    (pow_le_pow_left₀ (add_nonneg (Lib.Misc.enorm4_nonneg _) (Lib.Misc.enorm4_nonneg _)) (by linarith) 2)
  have hB := BX_pos X
  have hterm : ∀ i ∈ Finset.range ((n : ℕ) + 1), |Lib.Misc.kU m m' ^ i * ∑ γ, Lib.Misc.Am X i α γ *
      taylorCoeff ((n : ℕ) - i) (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' γ β)| ≤
      Fintype.card (LieIdx N) * BX X * max Cc 0 * Sz R * Y ^ (P₀ + 4) := by
    intro i hi
    have hi' : i ≤ (n : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hn : (n : ℕ) ≤ 2 := by omega
    rw [abs_mul, abs_pow]
    have h1 : |Lib.Misc.kU m m'| ^ i ≤ Y ^ 4 :=
      (pow_le_pow_left₀ (abs_nonneg _) hκ i).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hY (by omega))
    have h2 : |∑ γ, Lib.Misc.Am X i α γ * taylorCoeff ((n : ℕ) - i)
        (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' γ β)| ≤
        Fintype.card (LieIdx N) * (BX X * (max Cc 0 * Sz R * Y ^ P₀)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (g := fun _ => BX X * (max Cc 0 * Sz R * Y ^ P₀)) fun γ _ => ?_)
        (by simp)
      rw [abs_mul]
      exact mul_le_mul (by simpa using abs_Am_le X ⟨i, by omega⟩ α γ) (hF _ γ (by omega)) (abs_nonneg _) hB.le
    calc |Lib.Misc.kU m m'| ^ i * |∑ γ, Lib.Misc.Am X i α γ * taylorCoeff ((n : ℕ) - i)
          (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' γ β)|
        ≤ Y ^ 4 * (Fintype.card (LieIdx N) * (BX X * (max Cc 0 * Sz R * Y ^ P₀))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn3 : (((n : ℕ) + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : (n : ℕ) + 1 ≤ 3)
  have : 0 ≤ Fintype.card (LieIdx N) * BX X * max Cc 0 * Sz R * Y ^ (P₀ + 4) := by positivity
  nlinarith

/-! ## The transports of the slots -/

theorem abs_kU_cell (x₀ u : Dir → ℝ) : |Lib.Misc.kU (x₀ + u) x₀| ≤ (enorm4 x₀ + enorm4 u) * enorm4 u := by
  have e : Lib.Misc.kU (x₀ + u) x₀ = -((1 / 2 : ℝ) * ((2 * x₀ 0 + u 0) * u 1)) := by simp only [Lib.Misc.kU, Pi.add_apply]; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : |2 * x₀ 0| ≤ 2 * enorm4 x₀ := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (Lib.Misc.abs_le_enorm4 x₀ 0) (by norm_num)
  have a0 : |2 * x₀ 0 + u 0| ≤ 2 * (enorm4 x₀ + enorm4 u) := by
    have := (abs_add_le (2 * x₀ 0) (u 0)).trans (add_le_add h2 (Lib.Misc.abs_le_enorm4 u 0))
    have := Lib.Misc.enorm4_nonneg u
    linarith
  have := abs_mul_le_of a0 (Lib.Misc.abs_le_enorm4 u 1)
  linarith

/-- `λ` at the cell point `x₀` is at most `K(|x₀| + d)d`. -/
theorem lamCfg_le {k : ℕ} (c : Fin (k + 1) → JSlot N) :
    lamCfg b c (ptR (sCellPt b (c 0).1)) ≤
      (k + 1) * ((enorm4 (ptR (sCellPt b (c 0).1)) + cfgDist b c) * cfgDist b c) := by
  unfold lamCfg
  set x₀ := ptR (sCellPt b (c 0).1)
  have h : ∀ r, |Lib.Misc.kU ((jointSiteSites b).pos (c r).1) x₀| ≤ (enorm4 x₀ + cfgDist b c) * cfgDist b c := by
    intro r
    have e : (jointSiteSites b).pos (c r).1 = x₀ + ((jointSiteSites b).pos (c r).1 - x₀) := by abel
    rw [e]
    have hu := Lib.LatticeSym.cfgDist_ge (b := b) c r
    refine (abs_kU_cell _ _).trans ?_
    have h0 := Lib.Misc.enorm4_nonneg x₀
    have h1 := cfgDist_nonneg (b := b) c
    exact mul_le_mul (by linarith) hu (Lib.Misc.enorm4_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun r _ => h r).trans ?_
  simp

end YMFlow.M3.Proofs.TwoVertices
