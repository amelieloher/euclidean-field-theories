module

public import YMFlow.M1.Proofs.Stability.Core
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06

/-!
# Stability: the bound of `C̃_m - C_m` and of `K̂̃_m - K̂_m` on the cube minus the origin
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open YMFlow.Stability (epsI accum Body)
open scoped ENNReal

/-- The data used by the induction: the classes and the one-step relations (e.covstep). -/
structure CoreData (p : BlockParams) (η ν c0 ν0 θ μ : ℝ) (m0 : ℕ) (Kt : ℕ → Kern) : Prop where
  b_odd : Odd p.b
  proj : Symbols.Proj p.b p.r 1
  h0 : Kt 0 = Kseq p 0
  cls : ∀ i, 1 ≤ i → i ≤ m0 → InClass η ν (Kt i)
  clsS : ∀ m, InClass c0 ν0 (Kseq p m)
  clsY : ∀ i, i < m0 → InClass θ μ ((Kt i).prime p)
  covT : ∀ i < m0, ∀ k ∈ kbox, k ≠ 0 → ((Kt i).prime p).transInv k =
    piK k * (1 + conjSymbol p.b p.r 1 (Kt i).transInv k) * piK k
  covS : ∀ i, ∀ k ∈ kbox, k ≠ 0 → (Kseq p (i + 1)).transInv k =
    piK k * (1 + conjSymbol p.b p.r 1 (Kseq p i).transInv k) * piK k

theorem transInv_diff_bound (hL : Legendre.Stmt) (hLap : Facts.LaplacianStmt) {p : BlockParams}
    {η ν c0 ν0 θ μ CS : ℝ} {m0 : ℕ} {Kt : ℕ → Kern} (hD : CoreData p η ν c0 ν0 θ μ m0 Kt)
    (hη : 0 < η) (hν : 0 < ν) (hθ : 0 < θ) (hμ : 0 < μ) (hCS : 0 < CS)
    (hC : ∀ j, Symbols.Conj p.b p.r j CS) (m : ℕ) (hm : m ≤ m0) (hacc : accum p Kt m ≠ ⊤)
    {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    mnorm ((Kt m).transInv k - (Kseq p m).transInv k) ≤
      64 * CS * Aconst η θ * (accum p Kt m).toReal := by
  have hb := hD.b_odd.pos
  have hfin : ∀ i < m, epsI p Kt i ≠ ⊤ := fun i hi => epsI_ne_top_of_accum p hb Kt m hacc hi
  set δ : ℕ → (Dir → ℝ) → Matrix Dir Dir ℂ := fun i u =>
    (Kt (i + 1)).transInv u - ((Kt i).prime p).transInv u with hδ
  have hδb : ∀ i < m, ∀ u ∈ kbox, u ≠ 0 → mnorm (δ i u) ≤ Aconst η θ * (epsI p Kt i).toReal := by
    intro i hi u hu hu0
    exact delta_bound hL hLap (hD.cls (i + 1) (by omega) (by omega)) (hD.clsY i (by omega)) hη hν hθ hμ _
      (fun k hk => epsI_bound p Kt i (hfin i hi) hk) hu hu0
  have hA : 0 ≤ Aconst η θ := by unfold Aconst; positivity
  have hind := induct_transInv p.b p.r hD.b_odd hD.proj (fun i => (Kt i).transInv)
    (fun i => (Kseq p i).transInv) (fun i => ((Kt i).prime p).transInv) m
    (by rw [hD.h0]) (fun i hi k hk hk0 => hD.covT i (by omega) k hk hk0)
    (fun i _ k hk hk0 => hD.covS i k hk hk0)
    (fun i hi k hk hk0 => transDiff_perp hL (hD.cls (i + 1) (by omega) (by omega))
      (hD.clsY i (by omega)) hη hν hθ hμ hk hk0) m le_rfl k hk hk0
  rw [hind]
  refine (Lib.Misc.mnorm_sum _ _).trans ?_
  rw [accum_toReal p Kt m hb hfin, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h1 := Lib.Misc.mnorm_mul3_le (piK k) (conjSymbol p.b p.r (m - 1 - i) (fun u => (Kt (i + 1)).transInv u -
    ((Kt i).prime p).transInv u) k) (piK k)
  have hpi : mnorm (piK k) ≤ 2 := mnorm_piOf_le _
  have h2 := conj_norm_bound p.b p.r (m - 1 - i) CS (hC _) hD.b_odd
    (fun u => (Kt (i + 1)).transInv u - ((Kt i).prime p).transInv u)
    (Aconst η θ * (epsI p Kt i).toReal) (by positivity) (hδb i hi') hk hk0
  have hW := Lib.Torus.mnorm_nonneg (conjSymbol p.b p.r (m - 1 - i) (fun u => (Kt (i + 1)).transInv u -
    ((Kt i).prime p).transInv u) k)
  have hpi0 := Lib.Torus.mnorm_nonneg (piK k)
  have e : (((p.b : ℝ) ^ (m - 1 - i))⁻¹) ^ 2 = ((p.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm]
  rw [e] at h2
  calc mnorm (piK k * conjSymbol p.b p.r (m - 1 - i) (fun u => (Kt (i + 1)).transInv u -
        ((Kt i).prime p).transInv u) k * piK k)
      ≤ 16 * mnorm (piK k) * mnorm (conjSymbol p.b p.r (m - 1 - i) (fun u => (Kt (i + 1)).transInv u -
        ((Kt i).prime p).transInv u) k) * mnorm (piK k) := h1
    _ ≤ 16 * 2 * (CS * ((p.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) * (Aconst η θ * (epsI p Kt i).toReal)) * 2 := by
        gcongr
    _ = _ := by ring

end YMFlow.M1.Stability
