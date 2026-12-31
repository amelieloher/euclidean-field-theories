module

public import YMFlow.M2.Proofs.FixedField.P2.JWard
public import YMFlow.M2.Proofs.FixedField.P2.Fw
public import YMFlow.M2.Proofs.FixedField.P1.LWard
import YMFlow.Lib.Misc.Misc09

/-!
# l.fixedfield (i), helper: the Ward identity of `𝔣^W`

`𝔣^W(∇φ, A) = 0` (`FwF_ward`): by `J_grad`, `Σ_e J(g+z,e)(∇δ_x Z)_e = (∇ψ)_g` with `ψ = δ_xZ ∘ ⌊(·+z)/b⌋`
bounded, and `Q_D(∇ψ, w) = 0` for `D` with the Ward identity (`P1.Q_grad_left`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ} {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {b : ℕ} {CJ c₁ : ℝ} {D : Form N 2} {c M : ℝ}

theorem growsPoly_zero : GrowsPoly (0 : Field ℤ (Lie N)) := ⟨0, 0, fun e => by simp⟩

theorem Q_zero_left (D : Form N 2) (w : Field ℤ (Lie N)) : Qp D 0 w = 0 := by
  have h := Q_smul_left D 0 0 w
  rw [zero_smul, zero_mul] at h
  exact h

theorem Q_sum_left (hD : Dec2 D c M) (hc : 0 < c) {ι : Type} (s : Finset ι) {v : ι → Field ℤ (Lie N)}
    (hv : ∀ i, GrowsPoly (v i)) {w : Field ℤ (Lie N)} (hw : GrowsPoly w) :
    Qp D (∑ i ∈ s, v i) w = ∑ i ∈ s, Qp D (v i) w := by
  classical
  have hg : ∀ t : Finset ι, GrowsPoly (∑ i ∈ t, v i) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using (growsPoly_zero (N := N))
    | insert a t ha ih => rw [Finset.sum_insert ha]; exact growsPoly_add (hv a) ih
  induction s using Finset.induction_on with
  | empty => simpa using Q_zero_left D w
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Q_add_left hD hc (hv a) (hg t) hw, ih]

theorem growsPoly_sub {v v' : Field ℤ (Lie N)} (hv : GrowsPoly v) (hv' : GrowsPoly v') :
    GrowsPoly (v - v') := by
  rw [sub_eq_add_neg, show -v' = (-1 : ℝ) • v' by simp]
  exact growsPoly_add hv (growsPoly_smul _ hv')

theorem Q_sub_left (hD : Dec2 D c M) (hc : 0 < c) {v v' w : Field ℤ (Lie N)} (hv : GrowsPoly v)
    (hv' : GrowsPoly v') (hw : GrowsPoly w) : Qp D (v - v') w = Qp D v w - Qp D v' w := by
  rw [sub_eq_add_neg, Q_add_left hD hc hv (by simpa using growsPoly_smul (-1) hv') hw,
    show -v' = (-1 : ℝ) • v' by simp, Q_smul_left]
  ring

/-- The sum of `J` against the gradient of a point mass. -/
theorem sum_J_single (x : Pt ℤ) (Z : Lie N) (h : Link ℤ) :
    ∑ e ∈ linksG (Finsupp.single x Z), Jm Ustar h e (grad (⇑(Finsupp.single x Z)) e) =
      ∑ i : Dir, (Jm Ustar h ((x - unit i, i) : Link ℤ) Z - Jm Ustar h ((x, i) : Link ℤ) Z) := by
  classical
  by_cases hZ : Z = 0
  · subst hZ
    simp [linksG]
  have hx : x ∈ (Finsupp.single x Z).support := by simp [hZ]
  set L := linksG (Finsupp.single x Z)
  have hgr : ∀ e, grad (⇑(Finsupp.single x Z)) e =
      ∑ i : Dir, (Finsupp.single ((x - unit i, i) : Link ℤ) Z e - Finsupp.single ((x, i) : Link ℤ) Z e) := by
    intro e
    rw [← gradFin_apply, gradFin_single]
    simp
  have hone : ∀ a ∈ L, ∑ e ∈ L, Jm Ustar h e (Finsupp.single a Z e) = Jm Ustar h a Z := by
    intro a ha
    rw [Finset.sum_eq_single a (fun e _ hne => by simp [Ne.symm hne])
      (fun h' => absurd ha h')]
    simp
  have ha : ∀ i : Dir, ((x - unit i, i) : Link ℤ) ∈ L := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, i), Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩, rfl⟩)
  have hb : ∀ i : Dir, ((x, i) : Link ℤ) ∈ L := fun i =>
    Finset.mem_union_left _ (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
  simp_rw [hgr, map_sum, map_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, hone _ (ha i), hone _ (hb i)]

theorem growsPolyPt_single_cell (x : Pt ℤ) (Z : Lie N) (v : Pt ℤ) :
    GrowsPolyPt (fun y : Pt ℤ => (Finsupp.single x Z) (cellZ b (y + v))) :=
  ⟨‖Z‖, 0, fun y => by
    simp only [pow_zero, mul_one, Finsupp.single_apply]
    split_ifs <;> simp⟩

/-- **The summation-by-parts coefficients of `𝔣^W` vanish.** -/
theorem lam_FwF (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁)
    (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0)
    (hJg : ∀ (φ : Pt ℤ →₀ Lie N) (g : Link ℤ),
      ∑ e ∈ linksG φ, Jm Ustar g e (grad (⇑φ) e) = grad (fun x => φ (cellZ b x)) g)
    (x : Pt ℤ) (Z : Lie N) (e' : Link ℤ) (Y : Lie N) : lamW (FwF D Ustar b) e' Y x Z = 0 := by
  unfold lamW
  simp only [FwF_apply hD hc hJ, Matrix.cons_val_zero, Matrix.cons_val_one, Bw]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hw := growsPoly_jf hJ z e' Y
  simp_rw [← Q_sub_left hD hc (growsPoly_jf hJ z _ Z) (growsPoly_jf hJ z _ Z) hw]
  rw [← Q_sum_left hD hc Finset.univ (fun i => growsPoly_sub (growsPoly_jf hJ z _ Z) (growsPoly_jf hJ z _ Z)) hw]
  have hfield : (∑ i : Dir, (jf Ustar z ((x - unit i, i) : Link ℤ) Z - jf Ustar z ((x, i) : Link ℤ) Z)) =
      grad (fun y : Pt ℤ => (Finsupp.single x Z) (cellZ b (y + cpt z))) := by
    funext g
    simp only [Finset.sum_apply, Pi.sub_apply, jf]
    rw [← sum_J_single, hJg]
    simp only [grad, Lib.Misc.tl, Link.tgt]
    congr 2
    abel_nf
  rw [hfield]
  exact Q_grad_left hD hc hW (growsPolyPt_single_cell x Z _) hw

/-- **The Ward identity of `𝔣^W`.** -/
theorem FwF_ward (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁)
    (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0)
    (hJg : ∀ (φ : Pt ℤ →₀ Lie N) (g : Link ℤ),
      ∑ e ∈ linksG φ, Jm Ustar g e (grad (⇑φ) e) = grad (fun x => φ (cellZ b x)) g)
    (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N) : (FwF D Ustar b).evalFin ![gradFin φ, A] = 0 :=
  ward_of_lam _ (fun x Z e' Y => lam_FwF hD hc hJ hW hJg x Z e' Y) φ A

end YMFlow.M2.Proofs.FixedField.P2
