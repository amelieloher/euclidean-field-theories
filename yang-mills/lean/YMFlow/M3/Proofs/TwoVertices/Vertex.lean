module

public import YMFlow.M3.Proofs.TwoVertices.Taylor
public import YMFlow.M3.Proofs.TwoVertices.Sites
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.SUChart.SUChart05
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor08

/-!
# l.twovertices, helper: the raw coefficients of a vertex

The raw coefficients are those in transport frames composed with the inverse transports `Υ(m_r, x₀)` of the slots:
`P_α(t) = Σ_γ Π_r Υ(m_r,x₀)_{α_rγ_r} vertexFrame(c[γ])(t)`. The coefficients of `t^i` of a product of transports are at
most `(3B)^K(1+λ)^i`, `λ = Σ_r |kU(m_r,x₀)|`; so the decay of the vertex in transport frames gives
`|V c j| ≤ KV·C(1+λ)^j e^{-cd}`. At `t = 0` the raw coefficient is the one in transport frames (shift invariant).
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- A bound for the entries of `A_i`, `i ≤ 2`. -/
def BX (X : Lie N) : ℝ := 1 + ∑ i : Fin 3, ∑ α, ∑ β, |Lib.Misc.Am X i α β|

theorem BX_pos (X : Lie N) : 0 < BX X := by
  unfold BX
  positivity

theorem abs_Am_le (X : Lie N) (i : Fin 3) (α β : LieIdx N) : |Lib.Misc.Am X i α β| ≤ BX X := by
  unfold BX
  have h1 : |Lib.Misc.Am X i α β| ≤ ∑ β', |Lib.Misc.Am X i α β'| :=
    Finset.single_le_sum (f := fun β' => |Lib.Misc.Am X i α β'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
  have h2 : ∑ β', |Lib.Misc.Am X i α β'| ≤ ∑ α', ∑ β', |Lib.Misc.Am X i α' β'| :=
    Finset.single_le_sum (f := fun α' => ∑ β', |Lib.Misc.Am X i α' β'|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ α)
  have h3 : ∑ α', ∑ β', |Lib.Misc.Am X i α' β'| ≤ ∑ i' : Fin 3, ∑ α', ∑ β', |Lib.Misc.Am X i' α' β'| :=
    Finset.single_le_sum (f := fun i' : Fin 3 => ∑ α', ∑ β', |Lib.Misc.Am X i' α' β'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

/-- The coefficients of products of functions with geometric bounds. -/
theorem tc_prod_le {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ r, ContDiff ℝ 2 (f r)) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (h : ∀ r ∈ s, ∀ i : ℕ, i ≤ 2 → |taylorCoeff i (f r)| ≤ B * L ^ i) :
    ∀ i : ℕ, i ≤ 2 → |taylorCoeff i (fun t => ∏ r ∈ s, f r t)| ≤ (3 * B) ^ s.card * L ^ i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i hi
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    rcases i with _ | i
    · simp [taylorCoeff]
    · simp [taylorCoeff, iteratedDeriv_const]
      positivity
  | insert a s ha ih =>
    intro i hi
    have ih' := ih fun r hr => h r (Finset.mem_insert_of_mem hr)
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hs : ContDiff ℝ 2 (fun t => ∏ r ∈ s, f r t) := contDiff_prod fun r _ => hf r
    rw [Lib.Taylor.taylorCoeff_mul (hf a) hs hi]
    have hterm : ∀ l ∈ Finset.range (i + 1), |taylorCoeff l (f a) * taylorCoeff (i - l) (fun t => ∏ r ∈ s, f r t)|
        ≤ B * ((3 * B) ^ s.card * L ^ i) := by
      intro l hl
      have hl' : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [abs_mul]
      calc |taylorCoeff l (f a)| * |taylorCoeff (i - l) (fun t => ∏ r ∈ s, f r t)|
          ≤ (B * L ^ l) * ((3 * B) ^ s.card * L ^ (i - l)) :=
            mul_le_mul (h a (Finset.mem_insert_self _ _) l (by omega)) (ih' (i - l) (by omega)) (abs_nonneg _)
              (by positivity)
        _ = B * ((3 * B) ^ s.card * L ^ i) := by
            rw [show i = l + (i - l) by omega, pow_add]
            simp only [Nat.add_sub_cancel_left]
            ring
    calc |∑ l ∈ Finset.range (i + 1), taylorCoeff l (f a) * taylorCoeff (i - l) (fun t => ∏ r ∈ s, f r t)|
        ≤ ∑ l ∈ Finset.range (i + 1), B * ((3 * B) ^ s.card * L ^ i) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = (i + 1) * (B * ((3 * B) ^ s.card * L ^ i)) := by simp
      _ ≤ 3 * (B * ((3 * B) ^ s.card * L ^ i)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
          linarith
      _ = (3 * B) ^ (s.card + 1) * L ^ i := by ring

/-- The configuration with the colours `γ`. -/
def recol {k : ℕ} (c : Fin k → JSlot N) (γ : Fin k → LieIdx N) : Fin k → JSlot N := fun r => ((c r).1, γ r)

theorem cfgDist_recol {k : ℕ} (c : Fin (k + 1) → JSlot N) (γ : Fin (k + 1) → LieIdx N) :
    cfgDist b (recol c γ) = cfgDist b c := rfl

/-- The polynomial of the raw coefficients. -/
def rawPoly {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (c : Fin (k + 3) → JSlot N) (t : ℝ) : ℝ :=
  ∑ j : Fin 3, t ^ (j : ℕ) * V c j

theorem taylorCoeff_rawPoly {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (c : Fin (k + 3) → JSlot N)
    (j : Fin 3) : taylorCoeff j (rawPoly V c) = V c j := by
  unfold rawPoly
  rw [Lib.Taylor.taylorCoeff_sum (f := fun (i : Fin 3) (t : ℝ) => t ^ (i : ℕ) * V c i) _ (fun i => by fun_prop)
    (by omega)]
  rw [Finset.sum_eq_single j]
  · rw [Lib.Taylor.taylorCoeff_pow_mul, if_pos rfl]
  · intro i _ hi
    have : (j : ℕ) ≠ i := fun h => hi (Fin.ext h).symm
    rw [Lib.Taylor.taylorCoeff_pow_mul, if_neg this]
  · simp

/-- The transports of the slots from the cell point. -/
def slotUps (b : ℕ) (X : Lie N) {k : ℕ} (c : Fin k → JSlot N) (x₀ : Dir → ℝ) (γ : Fin k → LieIdx N) (t : ℝ) :
    ℝ :=
  ∏ r, Upsilon X t ((jointSiteSites b).pos (c r).1) x₀ (c r).2 (γ r)

theorem vertexFrame_recol (X : Lie N) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ)
    (c : Fin (k + 3) → JSlot N) (γ : Fin (k + 3) → LieIdx N) (t : ℝ) :
    vertexFrame b X V (recol c γ) t = ∑ β : Fin (k + 3) → LieIdx N,
      (∏ r, Upsilon X t (ptR (sCellPt b (c 0).1)) ((jointSiteSites b).pos (c r).1) (γ r) (β r)) *
        rawPoly V (recol c β) t := rfl

theorem exists_ne_of_ne {k : ℕ} {β β' : Fin k → LieIdx N} (h : β ≠ β') : ∃ r, β' r ≠ β r := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp h
  exact ⟨r, fun e => hr e.symm⟩

/-- **The raw polynomial from the frames.** -/
theorem rawPoly_eq (X : Lie N) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (c : Fin (k + 3) → JSlot N)
    (t : ℝ) : rawPoly V c t = ∑ γ : Fin (k + 3) → LieIdx N,
      slotUps b X c (ptR (sCellPt b (c 0).1)) γ t * vertexFrame b X V (recol c γ) t := by
  classical
  have hk : ∀ β : Fin (k + 3) → LieIdx N, ∑ γ : Fin (k + 3) → LieIdx N,
      slotUps b X c (ptR (sCellPt b (c 0).1)) γ t *
        ((∏ r, Upsilon X t (ptR (sCellPt b (c 0).1)) ((jointSiteSites b).pos (c r).1) (γ r) (β r)) *
          rawPoly V (recol c β) t) = (if β = fun r => (c r).2 then 1 else 0) * rawPoly V (recol c β) t := by
    intro β
    simp only [← mul_assoc, ← Finset.sum_mul, slotUps, ← Finset.prod_mul_distrib]
    congr 1
    have hpu := Finset.prod_univ_sum (fun _ : Fin (k + 3) => (Finset.univ : Finset (LieIdx N))) (fun r g =>
      Upsilon X t ((jointSiteSites b).pos (c r).1) (ptR (sCellPt b (c 0).1)) (c r).2 g *
        Upsilon X t (ptR (sCellPt b (c 0).1)) ((jointSiteSites b).pos (c r).1) g (β r))
    rw [Fintype.piFinset_univ] at hpu
    rw [← hpu]
    · have e2 : ∀ r, ∑ g ∈ Finset.univ, Upsilon X t ((jointSiteSites b).pos (c r).1) (ptR (sCellPt b (c 0).1))
          (c r).2 g * Upsilon X t (ptR (sCellPt b (c 0).1)) ((jointSiteSites b).pos (c r).1) g (β r) =
          (1 : LieEnd N) (c r).2 (β r) := by
        intro r
        rw [← Matrix.mul_apply, Lib.SUChart.Upsilon_inv]
      simp only [e2, Matrix.one_apply]
      by_cases hβ : β = fun r => (c r).2
      · subst hβ; simp
      · rw [if_neg hβ]
        obtain ⟨r, hr⟩ := exists_ne_of_ne hβ
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [if_neg hr])
  have e3 : ∑ γ : Fin (k + 3) → LieIdx N, slotUps b X c (ptR (sCellPt b (c 0).1)) γ t *
      vertexFrame b X V (recol c γ) t = ∑ β : Fin (k + 3) → LieIdx N, ∑ γ : Fin (k + 3) → LieIdx N,
      slotUps b X c (ptR (sCellPt b (c 0).1)) γ t *
        ((∏ r, Upsilon X t (ptR (sCellPt b (c 0).1)) ((jointSiteSites b).pos (c r).1) (γ r) (β r)) *
          rawPoly V (recol c β) t) := by
    rw [Finset.sum_comm]
    simp only [vertexFrame_recol, Finset.mul_sum]
  rw [e3]
  simp only [hk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem contDiff_slotUps (X : Lie N) {k : ℕ} (c : Fin k → JSlot N) (x₀ : Dir → ℝ) (γ : Fin k → LieIdx N) :
    ContDiff ℝ 2 (slotUps b X c x₀ γ) := by
  unfold slotUps
  exact contDiff_prod fun r _ => Lib.Taylor.smM_Upsilon X _ _ _ _

theorem contDiff_rawPoly {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (c : Fin (k + 3) → JSlot N) :
    ContDiff ℝ 2 (rawPoly V c) := by
  unfold rawPoly
  fun_prop

theorem contDiff_vertexFrame (X : Lie N) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ)
    (c : Fin (k + 3) → JSlot N) : ContDiff ℝ 2 (vertexFrame b X V c) := by
  have e : vertexFrame b X V c = fun t => ∑ β : Fin (k + 3) → LieIdx N,
      (∏ r, Upsilon X t (ptR (sCellPt b (c 0).1)) ((jointSiteSites b).pos (c r).1) (c r).2 (β r)) *
        rawPoly V (recol c β) t := rfl
  rw [e]
  exact ContDiff.sum fun β _ => (contDiff_prod fun r _ => Lib.Taylor.smM_Upsilon X _ _ _ _).mul (contDiff_rawPoly V _)

/-- The transport coefficient `λ` of a configuration. -/
def lamCfg (b : ℕ) {k : ℕ} (c : Fin k → JSlot N) (x₀ : Dir → ℝ) : ℝ :=
  ∑ r, |Lib.Misc.kU ((jointSiteSites b).pos (c r).1) x₀|

theorem lamCfg_nonneg {k : ℕ} (c : Fin k → JSlot N) (x₀ : Dir → ℝ) : 0 ≤ lamCfg b c x₀ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem tc_slotUps_le (X : Lie N) {k : ℕ} (c : Fin k → JSlot N) (x₀ : Dir → ℝ) (γ : Fin k → LieIdx N) (i : ℕ)
    (hi : i ≤ 2) : |taylorCoeff i (slotUps b X c x₀ γ)| ≤ (3 * BX X) ^ k * (1 + lamCfg b c x₀) ^ i := by
  have := tc_prod_le (Finset.univ : Finset (Fin k))
    (f := fun r t => Upsilon X t ((jointSiteSites b).pos (c r).1) x₀ (c r).2 (γ r))
    (B := BX X) (L := 1 + lamCfg b c x₀)
    (fun r => Lib.Taylor.smM_Upsilon X _ _ _ _) (BX_pos X).le (by linarith [lamCfg_nonneg (b := b) c x₀])
    (fun r _ i hi => by
      have e := congrFun (congrFun (tcM_Upsilon X ((jointSiteSites b).pos (c r).1) x₀ i) (c r).2) (γ r)
      simp only [Lib.Taylor.tcM_Scaling, Matrix.smul_apply, smul_eq_mul] at e
      rw [e, abs_mul, abs_pow]
      have h1 : |Lib.Misc.kU ((jointSiteSites b).pos (c r).1) x₀| ≤ 1 + lamCfg b c x₀ := by
        have := Finset.single_le_sum (f := fun r => |Lib.Misc.kU ((jointSiteSites b).pos (c r).1) x₀|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        unfold lamCfg
        linarith
      have h2 : |Lib.Misc.Am X i (c r).2 (γ r)| ≤ BX X := by
        have := abs_Am_le X ⟨i, by omega⟩ (c r).2 (γ r)
        simpa using this
      calc |Lib.Misc.kU ((jointSiteSites b).pos (c r).1) x₀| ^ i * |Lib.Misc.Am X i (c r).2 (γ r)|
          ≤ (1 + lamCfg b c x₀) ^ i * BX X :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 i) h2 (abs_nonneg _)
              (pow_nonneg (by linarith [lamCfg_nonneg (b := b) c x₀]) _)
        _ = BX X * (1 + lamCfg b c x₀) ^ i := by ring) i hi
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- The constant of the raw bound. -/
def KV (N : ℕ) (X : Lie N) (k : ℕ) : ℝ := (Fintype.card (LieIdx N) : ℝ) ^ (k + 3) * 3 * (3 * BX X) ^ (k + 3)

/-- **The raw coefficients of a vertex.** -/
theorem vertex_raw_le (X : Lie N) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) {C c : ℝ}
    (hV : ∀ (cfg : Fin (k + 3) → JSlot N) (j : Fin 3),
      |taylorCoeff j (vertexFrame b X V cfg)| ≤ C * Real.exp (-(c * cfgDist b cfg)))
    (cfg : Fin (k + 3) → JSlot N) (j : Fin 3) :
    |V cfg j| ≤ KV N X k * C * (1 + lamCfg b cfg (ptR (sCellPt b (cfg 0).1))) ^ (j : ℕ) *
      Real.exp (-(c * cfgDist b cfg)) := by
  set x₀ := ptR (sCellPt b (cfg 0).1)
  set L := lamCfg b cfg x₀
  set E := Real.exp (-(c * cfgDist b cfg))
  have hL : 0 ≤ L := lamCfg_nonneg cfg x₀
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hV cfg 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hj : (j : ℕ) ≤ 2 := by omega
  rw [← taylorCoeff_rawPoly V cfg j]
  have e : rawPoly V cfg = fun t => ∑ γ : Fin (k + 3) → LieIdx N,
      slotUps b X cfg x₀ γ t * vertexFrame b X V (recol cfg γ) t := funext (rawPoly_eq (b := b) X V cfg)
  rw [e, Lib.Taylor.taylorCoeff_sum _ (fun γ => (contDiff_slotUps X cfg x₀ γ).mul (contDiff_vertexFrame X V _)) hj]
  have hterm : ∀ γ : Fin (k + 3) → LieIdx N,
      |taylorCoeff j (fun t => slotUps b X cfg x₀ γ t * vertexFrame b X V (recol cfg γ) t)| ≤
        3 * ((3 * BX X) ^ (k + 3) * (1 + L) ^ (j : ℕ) * (C * E)) := by
    intro γ
    rw [Lib.Taylor.taylorCoeff_mul (contDiff_slotUps X cfg x₀ γ) (contDiff_vertexFrame X V _) hj]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hl : ∀ l ∈ Finset.range ((j : ℕ) + 1), |taylorCoeff l (slotUps b X cfg x₀ γ) *
        taylorCoeff ((j : ℕ) - l) (vertexFrame b X V (recol cfg γ))| ≤
          (3 * BX X) ^ (k + 3) * (1 + L) ^ (j : ℕ) * (C * E) := by
      intro l hl
      have hl' : l ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [abs_mul]
      have h1 := tc_slotUps_le (b := b) X cfg x₀ γ l (by omega)
      have h2 := hV (recol cfg γ) ⟨(j : ℕ) - l, by omega⟩
      rw [cfgDist_recol] at h2
      have h3 : (1 + L) ^ l ≤ (1 + L) ^ (j : ℕ) := pow_le_pow_right₀ (by linarith) hl'
      calc |taylorCoeff l (slotUps b X cfg x₀ γ)| * |taylorCoeff ((j : ℕ) - l) (vertexFrame b X V (recol cfg γ))|
          ≤ ((3 * BX X) ^ (k + 3) * (1 + L) ^ l) * (C * E) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by have := BX_pos X; positivity)
        _ ≤ (3 * BX X) ^ (k + 3) * (1 + L) ^ (j : ℕ) * (C * E) := by
            have := BX_pos X
            gcongr
    refine (Finset.sum_le_sum hl).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by have := BX_pos X; positivity)
    have : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hj
    push_cast
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun γ _ => hterm γ).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, KV]
  push_cast
  ring_nf
  rfl

/-- At `t = 0` the raw coefficient is the coefficient in transport frames. -/
theorem vertexFrame_zero (X : Lie N) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ)
    (c : Fin (k + 3) → JSlot N) : taylorCoeff 0 (vertexFrame b X V c) = V c 0 := by
  have hU : ∀ x y, Upsilon X 0 x y = 1 := by
    intro x y
    rw [Lib.SUChart.Upsilon_eq, mul_zero, Lib.SUChart.ex_zero]
  simp only [taylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  unfold vertexFrame
  simp only [hU, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun r => (c r).2)]
  · simp [Fin.sum_univ_three]
  · intro β _ hβ
    obtain ⟨r, hr⟩ := exists_ne_of_ne hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [if_neg hr]), zero_mul]
  · simp

end YMFlow.M3.Proofs.TwoVertices
