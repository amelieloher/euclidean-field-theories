module
public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Poly.PJ1
import YMFlow.Lib.Poly.PJ2
import YMFlow.Lib.Taylor.Taylor27

/-!
# l.localcoeff: the Taylor coefficients of `s̃_i^p ϱ̃_i^d` converge as `m → ∞` (12:315)

`Cv φ ψ`: the functions `φ m` and `ψ` are `C^∞` at `0` and every Taylor coefficient of `φ m` tends to that
of `ψ`. Closed under sums, products, `s·`, `1/φ`, `√φ` (by the same identities as `PBt`). If
`a_{m,h} → a_{∞,h}`, then `Ĝ_i` (for the numbers `a_{m+·,h}`) converges to `Ĝ_i` for the constant numbers
`a_{∞,h}`, and so does `τ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset Filter Topology

/-- Convergence of all Taylor coefficients at `0`. -/
def Cv (φ : ℕ → ℝ → ℝ) (ψ : ℝ → ℝ) : Prop :=
  (∀ m, Lib.Poly.Sm (φ m)) ∧ Lib.Poly.Sm ψ ∧ ∀ j, Tendsto (fun m => taylorCoeff j (φ m)) atTop (𝓝 (taylorCoeff j ψ))

theorem Cv.const {c : ℕ → ℝ} {c' : ℝ} (hc : Tendsto c atTop (𝓝 c')) :
    Cv (fun m _ => c m) (fun _ => c') := by
  refine ⟨fun _ => contDiffAt_const, contDiffAt_const, fun j => ?_⟩
  simp_rw [Lib.Misc.tc_const]
  split_ifs
  · exact hc
  · exact tendsto_const_nhds

theorem Cv.add {φ φ' : ℕ → ℝ → ℝ} {ψ ψ' : ℝ → ℝ} (h : Cv φ ψ) (h' : Cv φ' ψ') :
    Cv (fun m s => φ m s + φ' m s) (fun s => ψ s + ψ' s) := by
  refine ⟨fun m => (h.1 m).add (h'.1 m), h.2.1.add h'.2.1, fun j => ?_⟩
  simp_rw [Lib.Poly.tc_add (h.1 _) (h'.1 _)]
  rw [Lib.Poly.tc_add h.2.1 h'.2.1]
  exact (h.2.2 j).add (h'.2.2 j)

theorem Cv.mul {φ φ' : ℕ → ℝ → ℝ} {ψ ψ' : ℝ → ℝ} (h : Cv φ ψ) (h' : Cv φ' ψ') :
    Cv (fun m s => φ m s * φ' m s) (fun s => ψ s * ψ' s) := by
  refine ⟨fun m => (h.1 m).mul (h'.1 m), h.2.1.mul h'.2.1, fun j => ?_⟩
  simp_rw [Lib.Poly.tc_mul (h.1 _) (h'.1 _)]
  rw [Lib.Poly.tc_mul h.2.1 h'.2.1]
  exact tendsto_finsetSum _ fun l _ => (h.2.2 l).mul (h'.2.2 (j - l))

theorem Cv.pow {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} (h : Cv φ ψ) :
    ∀ p : ℕ, Cv (fun m s => φ m s ^ p) (fun s => ψ s ^ p)
  | 0 => by simpa using Cv.const (c := fun _ => (1 : ℝ)) tendsto_const_nhds
  | p + 1 => by simpa [pow_succ] using (h.pow p).mul h

theorem Cv.sum {ι : Type} (s : Finset ι) {φ : ι → ℕ → ℝ → ℝ} {ψ : ι → ℝ → ℝ}
    (h : ∀ x ∈ s, Cv (φ x) (ψ x)) : Cv (fun m t => ∑ x ∈ s, φ x m t) (fun t => ∑ x ∈ s, ψ x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cv.const (c := fun _ => (0 : ℝ)) tendsto_const_nhds
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (mem_insert_self x s)).add (ih fun y hy => h y (mem_insert_of_mem hy))

theorem Cv.pow_s {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} (h : Cv φ ψ) (p : ℕ) :
    Cv (fun m s => s ^ p * φ m s) (fun s => s ^ p * ψ s) := by
  refine ⟨fun m => (contDiffAt_id.pow p).mul (h.1 m), (contDiffAt_id.pow p).mul h.2.1, fun j => ?_⟩
  simp_rw [Lib.Poly.tc_pow_mul (h.1 _) p j]
  rw [Lib.Poly.tc_pow_mul h.2.1 p j]
  split_ifs
  · exact h.2.2 _
  · exact tendsto_const_nhds

theorem Cv.inv {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} (h : Cv φ ψ) (h0 : ∀ m, φ m 0 = 1) (h0' : ψ 0 = 1) :
    Cv (fun m s => (φ m s)⁻¹) (fun s => (ψ s)⁻¹) := by
  refine ⟨fun m => (h.1 m).inv (by rw [h0]; exact one_ne_zero),
    h.2.1.inv (by rw [h0']; exact one_ne_zero), fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · simp_rw [Lib.Taylor.taylorCoeff_zero_eq, h0, h0']
      exact tendsto_const_nhds
    · simp_rw [Lib.Poly.tc_inv_succ (h.1 _) (h0 _) j]
      rw [Lib.Poly.tc_inv_succ h.2.1 h0' j]
      refine (tendsto_finsetSum _ fun l hl => ?_).neg
      have hl' : l < j + 1 := mem_range.1 hl
      exact (h.2.2 (l + 1)).mul (ih _ (by omega))

theorem Cv.sqrt {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} (h : Cv φ ψ) (h0 : ∀ m, φ m 0 = 1) (h0' : ψ 0 = 1) :
    Cv (fun m s => Real.sqrt (φ m s)) (fun s => Real.sqrt (ψ s)) := by
  refine ⟨fun m => Lib.Poly.sqrt_sm (h.1 m) (h0 m), Lib.Poly.sqrt_sm h.2.1 h0', fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · simp_rw [Lib.Taylor.taylorCoeff_zero_eq, h0, h0']
      exact tendsto_const_nhds
    · simp_rw [Lib.Poly.tc_sqrt_succ (h.1 _) (h0 _) j]
      rw [Lib.Poly.tc_sqrt_succ h.2.1 h0' j]
      refine ((h.2.2 (j + 1)).sub (tendsto_finsetSum _ fun l hl => ?_)).div_const 2
      have hl' : l < j := mem_range.1 hl
      exact (ih _ (by omega)).mul (ih _ (by omega))

theorem Cv.congr {φ φ' : ℕ → ℝ → ℝ} {ψ ψ' : ℝ → ℝ} (h : Cv φ ψ) (e : ∀ m, φ m = φ' m) (e' : ψ = ψ') :
    Cv φ' ψ' := by
  have : φ = φ' := funext e
  subst this e'
  exact h

/-! ## `Ĝ_i` and `τ` -/

section Lim

variable {a : ℕ → ℕ → ℝ} {n : ℕ} {ainf : ℕ → ℝ}

/-- The constant numbers `a_{∞,h}`. -/
def aInf (ainf : ℕ → ℝ) : ℕ → ℕ → ℝ := fun _ h => ainf h

theorem gh_Cv (ha : ∀ h, h ∈ Icc 1 n → Tendsto (fun m => a m h) atTop (𝓝 (ainf h))) :
    ∀ i, Cv (fun m => Lib.Poly.gh a m n i) (Lib.Poly.gh (aInf ainf) 0 n i)
  | 0 => by simpa [Lib.Poly.gh] using Cv.const (c := fun _ => (1 : ℝ)) tendsto_const_nhds
  | i + 1 => by
    have hg := gh_Cv ha i
    have hD : Cv (fun m s => Lib.Poly.denom a m n i (Lib.Poly.gh a m n i s) s)
        (fun s => Lib.Poly.denom (aInf ainf) 0 n i (Lib.Poly.gh (aInf ainf) 0 n i s) s) := by
      unfold Lib.Poly.denom
      refine (Cv.const (c := fun _ => (1 : ℝ)) tendsto_const_nhds).add (Cv.sum _ fun h hh => ?_)
      have hc : Tendsto (fun m => a (m + i) h) atTop (𝓝 (aInf ainf (0 + i) h)) :=
        (ha h hh).comp (tendsto_add_atTop_nat i)
      refine (Cv.const hc).mul ?_
      have e : ∀ (g : ℝ → ℝ), (fun s => (s ^ 2 * g s) ^ h) = fun s => s ^ (2 * h) * (g s) ^ h := by
        intro g; funext s; ring
      exact Cv.congr ((hg.pow h).pow_s (2 * h)) (fun m => (e _).symm) (e _).symm
    have hDi := hD.inv (fun m => Lib.Poly.denom_zero a m n i _) (Lib.Poly.denom_zero _ 0 n i _)
    exact Cv.congr (hg.mul hDi) (fun m => by funext s; rw [Lib.Poly.gh, div_eq_mul_inv])
      (by funext s; rw [Lib.Poly.gh, div_eq_mul_inv])

theorem sr_Cv (ha : ∀ h, h ∈ Icc 1 n → Tendsto (fun m => a m h) atTop (𝓝 (ainf h))) (i p d : ℕ) :
    Cv (fun m => Lib.Poly.sr a m n i p d) (Lib.Poly.sr (aInf ainf) 0 n i p d) := by
  have hg := gh_Cv ha i
  have hg1 := gh_Cv ha (i + 1)
  have hsq := hg.sqrt (fun m => Lib.Poly.gh_zero a m n i) (Lib.Poly.gh_zero _ 0 n i)
  have hrh := (hg1.mul (hg.inv (fun m => Lib.Poly.gh_zero a m n i) (Lib.Poly.gh_zero _ 0 n i))).sqrt
    (fun m => by simp [Lib.Poly.gh_zero]) (by simp [Lib.Poly.gh_zero])
  have hall := ((hsq.pow p).mul (hrh.pow d)).pow_s p
  refine Cv.congr hall (fun m => ?_) ?_
  · rw [Lib.Poly.sr_eq]; funext s; simp [Lib.Poly.rh, div_eq_mul_inv]
  · rw [Lib.Poly.sr_eq]; funext s; simp [Lib.Poly.rh, div_eq_mul_inv]

/-- **The limit of `τ`** (12:315). -/
theorem tau_tendsto (ha : ∀ h, h ∈ Icc 1 n → Tendsto (fun m => a m h) atTop (𝓝 (ainf h)))
    (i j p d : ℕ) :
    Tendsto (fun m => Lib.Poly.tau a m n i j p d) atTop (𝓝 (Lib.Poly.tau (aInf ainf) 0 n i j p d)) :=
  (sr_Cv ha i p d).2.2 j

end Lim

end YMFlow.M2.Proofs.LocalCoeff
