module

public import YMFlow.M1.Defs.Nodes
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc04

/-!
# Realise, helper: the locality (i) of Statement 5.1

(note:1072) `(U_j)_e` is a function of the variables attached to the points within distance
`(R_0+2)(ℓ_1+⋯+ℓ_j)` of `ℓ_j y`; by induction on `j` with Axiom a.average(i) (`Q_local`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Realise

open YMFlow

section Zmod

variable {L : ℕ+}

variable {L0 : ℕ+}

end Zmod

section Flow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem coarsePt_eq {j : ℕ} (hj : F.Def (j + 1)) (y : Pt (Torus (F.side (j + 1)))) :
    coarsePt (F.side_succ hj) y = fun α => Lib.LatticeSym.scl K.b (F.side j) (F.side (j + 1)) (y α) := rfl

theorem attachPt_succ {j : ℕ} (hj : F.Def (j + 1)) (y : Pt (Torus (F.side (j + 1)))) :
    F.attachPt (j + 1) y = F.attachPt j (coarsePt (F.side_succ hj) y) := by
  funext α
  rw [Lib.LatticeSym.attachPt_eq, Lib.LatticeSym.attachPt_eq, coarsePt_eq F hj]
  show Lib.LatticeSym.scl (K.b ^ (j + 1)) (F.side 0) (F.side (j + 1)) (y α) =
    Lib.LatticeSym.scl (K.b ^ j) (F.side 0) (F.side j) (Lib.LatticeSym.scl K.b (F.side j) (F.side (j + 1)) (y α))
  have h0 : (F.side 0 : ℕ) = K.b ^ j * F.side j := Lib.LatticeSym.side_zero F hj.prev
  rw [Lib.LatticeSym.scl_congr h0 (Lib.LatticeSym.scl K.b (F.side j) (F.side (j + 1)) (y α)) (K.b * (y α).val) rfl]
  unfold Lib.LatticeSym.scl
  push_cast
  ring_nf

theorem attachPt_zero (y : Pt (Torus (F.side 0))) : F.attachPt 0 y = y := by
  funext α
  simp [Flow.attachPt]

theorem sum_bound (K : Construction N ε) (j : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 j, K.b ^ i + 3 ≤ 3 * K.b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    have h3 := K.three_le_b
    have : 3 * K.b ^ j ≤ K.b ^ j * K.b := by nlinarith [Nat.zero_le (K.b ^ j)]
    nlinarith

theorem rad_succ (j : ℕ) :
    Lib.Misc.rad K j + K.R₀ * K.b ^ (j + 1) ≤ Lib.Misc.rad K (j + 1) := by
  unfold Lib.Misc.rad
  rw [Finset.sum_Icc_succ_top (by omega), mul_add]
  have : K.R₀ * K.b ^ (j + 1) ≤ (K.R₀ + 2) * K.b ^ (j + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem local_aux : ∀ (j : ℕ) (h : F.Def j) (e : Link (Torus (F.side j)))
    (S : Set (Pt (Torus (F.side 0)))) (x x' : F.chainSpace j),
    (∀ z, pdist z (F.attachPt j e.1) ≤ Lib.Misc.rad K j → z ∈ S) → F.chainAgree S j x x' →
    F.chainU j h x e = F.chainU j h x' e
  | 0, h, e, S, x, x', hS, hag => by
    refine hag e (hS _ ?_)
    rw [attachPt_zero, Lib.LatticeSym.pdist_self]
    exact Nat.zero_le _
  | j + 1, h, e, S, x, x', hS, hag => by
    obtain ⟨hag0, hagζ, hagω⟩ := hag
    have hζ : x.2.1 e = x'.2.1 e := hagζ e (hS _ (by rw [Lib.LatticeSym.pdist_self]; exact Nat.zero_le _))
    have hsucc := F.side_succ h
    have hdist : ∀ y y' : Pt (Torus (F.side (j + 1))),
        pdist (coarsePt hsucc y) (coarsePt hsucc y') ≤ K.R₀ * K.b →
        pdist (F.attachPt (j + 1) y) (F.attachPt (j + 1) y') ≤ K.R₀ * K.b ^ (j + 1) := by
      intro y y' hyy
      rw [attachPt_succ F h, attachPt_succ F h]
      refine (Lib.LatticeSym.pdist_attachPt F h.prev _ _).trans ?_
      calc K.b ^ j * pdist (coarsePt hsucc y) (coarsePt hsucc y') ≤ K.b ^ j * (K.R₀ * K.b) :=
            Nat.mul_le_mul_left _ hyy
        _ = K.R₀ * K.b ^ (j + 1) := by ring
    have hQ : K.Q hsucc (F.chainU j h.prev x.1) x.2.2 e =
        K.Q hsucc (F.chainU j h.prev x'.1) x'.2.2 e := by
      refine K.Q_local hsucc e _ _ _ _ ?_ ?_
      · intro f hf
        have hf' : pdist f.1 (coarsePt hsucc e.1) ≤ K.R₀ * K.b := hf
        refine local_aux j h.prev f S x.1 x'.1 (fun z hz => hS z ?_) hag0
        have h1 : pdist (F.attachPt j f.1) (F.attachPt (j + 1) e.1) ≤ K.R₀ * K.b ^ (j + 1) := by
          rw [attachPt_succ F h]
          refine (Lib.LatticeSym.pdist_attachPt F h.prev _ _).trans ?_
          calc K.b ^ j * pdist f.1 (coarsePt hsucc e.1) ≤ K.b ^ j * (K.R₀ * K.b) :=
                Nat.mul_le_mul_left _ hf'
            _ = K.R₀ * K.b ^ (j + 1) := by ring
        have h2 := rad_succ (K := K) j
        have h3 := Lib.LatticeSym.pdist_triangle_Realise z (F.attachPt j f.1) (F.attachPt (j + 1) e.1)
        omega
      · intro z hz
        refine hagω z (hS _ ?_)
        have := hdist z.base e.1 hz
        have h2 := rad_succ (K := K) j
        omega
    show x.2.1 e * _ = x'.2.1 e * _
    rw [hζ, hQ]

end Flow

end YMFlow.M1.Realise
