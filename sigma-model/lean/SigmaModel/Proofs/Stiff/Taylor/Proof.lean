module

public import SigmaModel.Proofs.Stiff.Taylor.Decomposition
public import SigmaModel.Proofs.Compact.Force.Prediction
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# ConditionalTaylor, P2:L2523–2536

The mixed jets of order one to four, containing at least one fine coordinate, of the remainder
of the conditional potential are bounded by `C τ^(4-m) e^(-rate · diam)`.  Each term of the
decomposition of `Decomposition.lean` is bounded and summed; the term depending on the coarse
field alone has no such jet, and the cutoff logarithms have only jets at a single site, where
the factor `b⁻¹ ≤ τ²` supplies the missing two orders.
-/

public section

namespace SigmaModel.ConditionalTaylor

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Matrix Topology

namespace Pt

variable {K : Consts} {d : ℕ} (P : Pt K d)

/-- Smoothness near the base point and a bound of the jet of the statement. -/
def Small (C : ℝ) (f : P.Par → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f P.Q.U ∧ ‖P.Q.jet f (a := P.m) fun i => i‖ ≤ C

theorem Small.mono {C C' : ℝ} {f : P.Par → ℝ} (h : P.Small C f) (hC : C ≤ C') :
    P.Small C' f :=
  ⟨h.1, h.2.trans hC⟩

theorem Small.add {C C' : ℝ} {f g : P.Par → ℝ} (hf : P.Small C f) (hg : P.Small C' g) :
    P.Small (C + C') (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have h : P.Q.jet (fun p => f p + g p) (a := P.m) (fun i => i) =
      P.Q.jet f (a := P.m) (fun i => i) + P.Q.jet g (a := P.m) (fun i => i) := by
    unfold JetData.jet
    rw [show (fun p => f p + g p) = f + g from rfl,
      iteratedFDeriv_add_apply (JetData.contDiffAt_of hf.1 _) (JetData.contDiffAt_of hg.1 _),
      _root_.add_apply]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add hf.2 hg.2)

theorem Small.sum {ι : Type*} {s : Finset ι} {C : ι → ℝ} {f : ι → P.Par → ℝ}
    (hm : P.m ≠ 0) (h : ∀ i ∈ s, P.Small (C i) (f i)) :
    P.Small (∑ i ∈ s, C i) (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, ?_⟩
    have h0 : P.Q.jet (fun _ => (0 : ℝ)) (a := P.m) (fun i => i) = 0 := by
      unfold JetData.jet
      rw [iteratedFDeriv_const_of_ne hm]
      rfl
    simp only [Finset.sum_empty, h0, norm_zero, le_refl]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add P
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Small.const_mul {C : ℝ} {f : P.Par → ℝ} (hf : P.Small C f) (c : ℝ) :
    P.Small (|c| * C) (fun p => c * f p) := by
  refine ⟨contDiffOn_const.mul hf.1, ?_⟩
  have h : P.Q.jet (fun p => c * f p) (a := P.m) (fun i => i) =
      c • P.Q.jet f (a := P.m) (fun i => i) := by
    unfold JetData.jet
    rw [show (fun p => c * f p) = fun p => c • f p from rfl,
      iteratedFDeriv_const_smul_apply' (JetData.contDiffAt_of hf.1 _), smul_apply]
  rw [h, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hf.2 (abs_nonneg _)

/-- A function invariant under translation along one of the directions has no jet. -/
theorem jet_of_invariant {f : P.Par → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f P.Q.U) (i : Fin P.m)
    (h : ∀ (p : P.Par) (t : ℝ), f (p + t • P.dir i) = f p) :
    P.Q.jet f (a := P.m) (fun i => i) = 0 := by
  refine JetData.jet_eq_zero (Q := P.Q) (v := P.dir i) hf (fun p hp => ?_) _ i rfl
  have hd : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (P.Q.isOpen.mem_nhds hp)).differentiableAt (by simp)
  rw [← DifferentiableAt.lineDeriv_eq_fderiv hd]
  unfold lineDeriv
  simp only [h, deriv_const]

/-- Jets of order four at a block anchor, with decay between any two labels. -/
theorem small_of_bd {z : P.g.Y} {f : P.Par → ℝ} {C : ℝ} (hf : P.Q.Bd z 4 f 4 C 0)
    (hm : P.m ≤ 4) (u v : Fin P.m) :
    P.Small (C * P.τ ^ (4 - P.m) *
      (Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) *
        Real.exp (-(K.r / 2) * P.dist z (P.lab u)))) f := by
  refine ⟨hf.smooth, (hf.bound P.m hm _).trans ?_⟩
  change C * P.τ ^ ((4 : ℤ) - P.m) *
    Real.exp (-K.r * max 0 (P.Q.reach z (a := P.m) fun i => i)) ≤ _
  have hz : P.τ ^ ((4 : ℤ) - P.m) = P.τ ^ (4 - P.m) := by
    rw [← zpow_natCast, Nat.cast_sub hm]
    rfl
  rw [hz]
  have hτ : 0 < P.τ := P.τ_pos
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hf.nonneg (pow_nonneg hτ.le _))
  rw [← Real.exp_add, Real.exp_le_exp]
  set R := P.Q.reach z (a := P.m) fun i => i with hR
  have hu : P.dist z (P.lab u) ≤ R := JetData.le_reach (Q := P.Q) (a := P.m) (fun i => i) u
  have hv : P.dist z (P.lab v) ≤ R := JetData.le_reach (Q := P.Q) (a := P.m) (fun i => i) v
  have htri : P.dist (P.lab u) (P.lab v) ≤ P.dist z (P.lab u) + P.dist z (P.lab v) := by
    have h := P.Q.δ_triangle (P.lab u) z (P.lab v)
    have hc : P.dist (P.lab u) z = P.dist z (P.lab u) :=
      congrArg Nat.cast (Bg.PathGeometry.dist_comm _ _)
    change P.dist (P.lab u) (P.lab v) ≤ P.dist (P.lab u) z + P.dist z (P.lab v) at h
    linarith
  have h0 : 0 ≤ P.dist (P.lab u) (P.lab v) := P.dist_nonneg' _ _
  have hr := K.r_nonneg
  have hmax : R ≤ max 0 R := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hmax hr,
    mul_le_mul_of_nonneg_left (show P.dist (P.lab u) (P.lab v) ≤ 2 * R by linarith) hr,
    mul_le_mul_of_nonneg_left hu hr, mul_nonneg hr h0]

/-- The weighted row sum of the precision matrix in the coarse distance. -/
theorem row_bound {csp B MK : ℝ} (hcsp : 0 < csp) (hB : 0 ≤ B) (hL : 8 ≤ P.g.L * csp)
    (hK : ∀ x y, |P.D.incoming.K x y| ≤ B * Real.exp (-2 * csp * siteDist x y))
    (hMK : ∀ x : P.g.X, ∑ y, Real.exp (-csp * siteDist x y) ≤ MK) (x : P.g.X) :
    ∑ w, |P.Am x w| * Real.exp (3 * P.dist (P.g.index x) (P.g.index w)) ≤
      B * Real.exp 6 * MK + 1 := by
  have hKe (w : P.g.X) : |P.D.incoming.K x w| *
      Real.exp (3 * P.dist (P.g.index x) (P.g.index w)) ≤
      B * Real.exp 6 * Real.exp (-csp * siteDist x w) := by
    refine (mul_le_mul_of_nonneg_right (hK x w) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc B, mul_assoc B, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hd : (P.g.L : ℝ) * (P.dist (P.g.index x) (P.g.index w) - 2) ≤ (siteDist x w : ℝ) :=
      (CutGridDistance.proof.1 P.g P.legal).1 x w
    have h0 : (0 : ℝ) ≤ siteDist x w := Nat.cast_nonneg _
    set δ := P.dist (P.g.index x) (P.g.index w)
    have hcd : 0 ≤ csp * siteDist x w := mul_nonneg hcsp.le h0
    rcases le_or_gt δ 2 with h2 | h2
    · linarith
    · have h3 : 8 * (δ - 2) ≤ (P.g.L * csp) * (δ - 2) :=
        mul_le_mul_of_nonneg_right hL (by linarith)
      have h4 := mul_le_mul_of_nonneg_left hd hcsp.le
      nlinarith
  have hgram : ∑ w, |((P.g.Q P.D.φ).transpose * P.g.Q P.D.φ) x w| *
      Real.exp (3 * P.dist (P.g.index x) (P.g.index w)) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun w _ => ?_)
      (CompactForce.gram_row P.bump P.g P.Q_sum x)
    by_cases h : P.g.Q P.D.φ (P.g.index x) w = 0
    · rw [CompactForce.gram_entry, h, mul_zero, abs_zero, zero_mul]
    · have hi : P.g.index w = P.g.index x := P.Q_index h
      have h0 : P.dist (P.g.index x) (P.g.index x) = 0 := by
        change ((siteDist (P.g.index x) (P.g.index x) : ℕ) : ℝ) = 0
        rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero]
      rw [hi, h0, mul_zero, Real.exp_zero, mul_one]
  have hsum : ∑ w, |P.D.incoming.K x w| *
      Real.exp (3 * P.dist (P.g.index x) (P.g.index w)) ≤ B * Real.exp 6 * MK := by
    refine (Finset.sum_le_sum fun w _ => hKe w).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hMK x) (mul_nonneg hB (Real.exp_nonneg _))
  refine le_trans (Finset.sum_le_sum fun w _ => ?_)
    (le_of_eq_of_le Finset.sum_add_distrib (add_le_add hsum hgram))
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  exact abs_add_le _ _

/-- A double sum of pair terms. -/
theorem small_pairs {f : P.g.X → P.g.X → P.Par → ℝ} {M : Matrix P.g.X P.g.X ℝ} {C S N : ℝ}
    (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hf : ∀ x w, P.Q.Bd (P.g.index x) 4 (f x w) 4
      (C * Real.exp (3 * P.dist (P.g.index x) (P.g.index w))) 0)
    (hM : ∀ x w, |M x w| ≤ |P.Am x w|)
    (hrow : ∀ x, ∑ w, |P.Am x w| * Real.exp (3 * P.dist (P.g.index x) (P.g.index w)) ≤ S)
    (hm : P.m ≠ 0) (hm4 : P.m ≤ 4) (u v : Fin P.m)
    (hN : ∑ x, Real.exp (-(K.r / 2) * P.dist (P.g.index x) (P.lab u)) ≤ N) :
    P.Small (C * S * N * P.τ ^ (4 - P.m) *
      Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)))
      (fun p => ∑ x, ∑ w, M x w * f x w p) := by
  set T := P.τ ^ (4 - P.m) with hT
  set E := Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) with hE
  have hτ : 0 < P.τ := P.τ_pos
  have hTE : 0 ≤ C * T * E := mul_nonneg (mul_nonneg hC (pow_nonneg hτ.le _)) (Real.exp_nonneg _)
  have hx (x : P.g.X) : P.Small (C * T * E * S *
      Real.exp (-(K.r / 2) * P.dist (P.g.index x) (P.lab u)))
      (fun p => ∑ w, M x w * f x w p) := by
    set X := Real.exp (-(K.r / 2) * P.dist (P.g.index x) (P.lab u)) with hX
    refine (Small.sum P (s := Finset.univ) (C := fun w => C * T * E * X *
      (|P.Am x w| * Real.exp (3 * P.dist (P.g.index x) (P.g.index w))))
      (f := fun w p => M x w * f x w p) hm fun w _ => ?_).mono P ?_
    · refine ((P.small_of_bd (hf x w) hm4 u v).const_mul P (M x w)).mono P ?_
      refine (mul_le_mul_of_nonneg_right (hM x w) ?_).trans_eq ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (pow_nonneg hτ.le _))
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      · ring
    · rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hrow x)
        (mul_nonneg hTE (Real.exp_nonneg _))).trans_eq ?_
      ring
  refine (Small.sum P (s := Finset.univ) (f := fun x p => ∑ w, M x w * f x w p) hm
    fun x _ => hx x).mono P ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hN (mul_nonneg hTE hS)).trans_eq ?_
  ring

/-- The part depending on the coarse field alone has no jet with a fine coordinate. -/
theorem small_offset (F : Funs d K.χ) (i₀ : Fin P.m) (x₀ : P.g.X) (hx₀ : P.I i₀ = .inl x₀) :
    P.Small 0 P.offset := by
  have hPV (x : P.g.X) : ContDiffOn ℝ (⊤ : ℕ∞) (P.PV x) P.Q.U := by
    obtain ⟨_, _, h⟩ := PV_bd F
    exact (h P x).smooth
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) P.offset P.Q.U :=
    contDiffOn_const.sub (ContDiffOn.div_const (ContDiffOn.sum fun x _ =>
      ContDiffOn.sum fun w _ => contDiffOn_const.mul ((hPV x).inner ℝ (hPV w))) _)
  refine ⟨hs, le_of_eq ?_⟩
  rw [P.jet_of_invariant hs i₀ fun q t => ?_, norm_zero]
  have hdir : (P.dir i₀).1 = 0 := by
    unfold dir
    rw [hx₀]
  have he : (q + t • P.dir i₀).1 = q.1 := by
    rw [Prod.fst_add, Prod.smul_fst, hdir, smul_zero, add_zero]
  unfold offset PV Vh
  rw [he]

/-- A cutoff logarithm has only jets at its own site. -/
theorem small_logTerm {x : P.g.X} {Cl : ℝ} (hCl : 0 ≤ Cl)
    (hbd : P.Q.Bd (P.g.index x) 4 (P.logTerm x) 2 Cl 0) (hm4 : P.m ≤ 4)
    (hb : (P.τ ^ 2)⁻¹ ≤ P.D.b) (i₀ : Fin P.m) (x₀ : P.g.X) (hx₀ : P.I i₀ = .inl x₀)
    (u v : Fin P.m) :
    P.Small (if x = x₀ then Cl * P.τ ^ (4 - P.m) *
        Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) else 0)
      (fun w => (2 * P.D.b)⁻¹ * P.logTerm x w) := by
  have hτ : 0 < P.τ := P.τ_pos
  have hb0 : 0 < P.D.b := lt_of_lt_of_le (inv_pos.mpr (pow_pos hτ 2)) hb
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (P.logTerm x) P.Q.U := hbd.smooth
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (2 * P.D.b)⁻¹ * P.logTerm x w) P.Q.U :=
    contDiffOn_const.mul hs
  by_cases hall : ∀ i, P.I i = .inl x
  · have hxx : x = x₀ := Sum.inl_injective ((hall i₀).symm.trans hx₀)
    rw [ite_eq_left hxx]
    have hlab (i : Fin P.m) : P.lab i = P.g.index x := by
      unfold lab
      rw [hall i]
      rfl
    have hE1 : Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) = 1 := by
      rw [hlab, hlab, P.dist_self', mul_zero, Real.exp_zero]
    have hz : 0 ≤ Cl * P.τ ^ ((2 : ℤ) - P.m) :=
      mul_nonneg hCl (JetData.tau_zpow_pos (Q := P.Q) _).le
    have hj : ‖P.Q.jet (P.logTerm x) (a := P.m) fun i => i‖ ≤ Cl * P.τ ^ ((2 : ℤ) - P.m) := by
      have h1 : ‖P.Q.jet (P.logTerm x) (a := P.m) fun i => i‖ ≤ Cl * P.τ ^ ((2 : ℤ) - P.m) *
          Real.exp (-K.r * max 0 (P.Q.reach (P.g.index x) (a := P.m) fun i => i)) :=
        hbd.bound P.m hm4 fun i => i
      refine h1.trans (mul_le_of_le_one_right hz (Real.exp_le_one_iff.mpr ?_))
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr K.r_nonneg) (le_max_left _ _)
    have hbi : |(2 * P.D.b)⁻¹| ≤ P.τ ^ 2 := by
      rw [abs_of_pos (inv_pos.mpr (mul_pos two_pos hb0))]
      refine le_trans ?_ (inv_le_of_inv_le₀ (pow_pos hτ 2) hb)
      exact inv_anti₀ hb0 (by linarith)
    have hpow : P.τ ^ 2 * P.τ ^ ((2 : ℤ) - P.m) = P.τ ^ (4 - P.m) := by
      rw [← zpow_natCast P.τ 2, ← zpow_natCast P.τ (4 - P.m), ← zpow_add₀ hτ.ne',
        Nat.cast_sub hm4]
      congr 1
      push_cast
      ring
    have hS : P.Small (Cl * P.τ ^ ((2 : ℤ) - P.m)) (P.logTerm x) := ⟨hs, hj⟩
    refine (hS.const_mul P _).mono P ?_
    refine (mul_le_mul_of_nonneg_right hbi hz).trans_eq ?_
    rw [hE1, mul_one, ← hpow]
    ring
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hnonneg : 0 ≤ (if x = x₀ then Cl * P.τ ^ (4 - P.m) *
        Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) else 0) := by
      split_ifs
      · exact mul_nonneg (mul_nonneg hCl (pow_nonneg hτ.le _)) (Real.exp_nonneg _)
      · exact le_rfl
    refine ⟨hsm, le_trans (le_of_eq ?_) hnonneg⟩
    rw [P.jet_of_invariant hsm i fun q t => ?_, norm_zero]
    have h0 : P.read x (P.dir i) = 0 := by
      by_contra h
      exact hi ((P.read_dir x i).2 h)
    have he : P.read x (q + t • P.dir i) = P.read x q := by
      rw [map_add, map_smul, h0, smul_zero, add_zero]
    simp only [logTerm, uu, ← read_apply, he]

/-- The bound of every jet of the statement, for every pair of its labels. -/
theorem main_bound (hd : 2 ≤ d) (F : Funs d K.χ) (hr : 0 < K.r) {csp M M' : ℝ} (hcsp : 0 < csp)
    (hM : 0 < M) (hM' : 0 < M') (L : ℕ) (hL : 8 ≤ L * csp) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pt K d, P.g.L = L → 1 ≤ P.m → P.m ≤ 4 →
      (∃ i, (P.I i).isLeft) → (P.τ ^ 2)⁻¹ ≤ P.D.b → ∀ p : ℝ,
      Pred.StepRegular P.τ csp P.D.b (fun _ => M) M' p P.D.incoming.U P.D.incoming.K →
      (∀ x y, |P.D.incoming.K x y| ≤ K.B * Real.exp (-2 * csp * siteDist x y)) →
      P.Am.transpose = P.Am →
      P.Am * P.g.P P.D.φ P.D.incoming.K = (P.g.Q P.D.φ).transpose →
      ∀ u v : Fin P.m, ‖P.Q.jet P.Rfun (a := P.m) fun i => i‖ ≤
        C * P.τ ^ (4 - P.m) * Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) := by
  obtain ⟨Ci, hCi, hinc⟩ := incoming_bound hd F hr hcsp K.B_pos hM hM' L hL
  obtain ⟨Cb, hCb, hblock⟩ := blockTerm_bd F
  obtain ⟨CA, hCA, hAA⟩ := pairAA_bd F
  obtain ⟨CE, hCE, hAE⟩ := pairAE_bd F
  obtain ⟨Cl, hCl, hlog⟩ := log_bd F
  obtain ⟨Mm, hMm, hmass⟩ := CompactQuartic.exp_mass (show 0 < K.r / 2 by positivity)
  obtain ⟨MK, hMK, hmassK⟩ := CompactQuartic.exp_mass hcsp
  set N : ℝ := (L + 1 : ℝ) ^ 2 * Mm with hN
  set S : ℝ := K.B * Real.exp 6 * MK + 1 with hS
  have hN0 : 0 ≤ N := by positivity
  have hS0 : 0 ≤ S := by
    have := K.B_pos
    positivity
  refine ⟨Ci + Cb * Mm + CA * S * N + CE * S * N + Cl + 1, by positivity, ?_⟩
  intro P hPL hm1 hm4 hleft hb p hstep hK hA hAP u v
  have hm : P.m ≠ 0 := by omega
  have hτ : 0 < P.τ := P.τ_pos
  have hb0 : 0 < P.D.b := lt_of_lt_of_le (inv_pos.mpr (pow_pos hτ 2)) hb
  set T := P.τ ^ (4 - P.m) with hT
  set E := Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) with hE
  have hT0 : 0 ≤ T := pow_nonneg hτ.le _
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  -- the masses
  have hmassY : ∑ Y, Real.exp (-(K.r / 2) * P.dist Y (P.lab u)) ≤ Mm := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun Y _ => ?_))
      (hmass P.g.coarse (P.lab u))
    rw [show P.dist Y (P.lab u) = siteDist (P.lab u) Y from
      congrArg Nat.cast (Bg.PathGeometry.dist_comm _ _)]
  have hmassX : ∑ x, Real.exp (-(K.r / 2) * P.dist (P.g.index x) (P.lab u)) ≤ N := by
    refine (sum_block_le P.g P.legal
      (fun Y => Real.exp (-(K.r / 2) * P.dist Y (P.lab u))) fun _ => Real.exp_nonneg _).trans ?_
    rw [hPL]
    exact mul_le_mul_of_nonneg_left hmassY (by positivity)
  -- the incoming energy
  have h1 : P.Small (Ci * T * E) P.incomingTerm := by
    obtain ⟨hs, hj⟩ := hinc P hPL p hb0 hstep hK
    exact ⟨hs, hj P.m hm1 hm4 (fun i => i) u v⟩
  -- the block terms
  have h2 : P.Small (Cb * Mm * T * E) (fun w => ∑ Y, P.blockTerm Y w) := by
    refine (Small.sum P (s := Finset.univ) (f := fun Y => P.blockTerm Y) hm fun Y _ =>
      P.small_of_bd (hblock P Y) hm4 u v).mono P ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmassY hE0)
      (mul_nonneg hCb hT0)).trans_eq ?_
    ring
  -- the pair terms
  have hrow (x : P.g.X) := P.row_bound hcsp K.B_pos.le (by rw [hPL]; exact hL) hK
    (hmassK P.g.fine) x
  have h3 : P.Small (CA * S * N * T * E)
      (fun w => ∑ x, ∑ y, P.Am x y / 2 * P.pairAA x y w) :=
    P.small_pairs (M := fun x y => P.Am x y / 2) (f := fun x y => P.pairAA x y) hCA hS0
      (fun x y => hAA P x y) (fun x y => by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        exact half_le_self (abs_nonneg _)) hrow hm hm4 u v hmassX
  have h4 : P.Small (CE * S * N * T * E) (fun w => ∑ x, ∑ y, P.Am x y * P.pairAE x y w) :=
    P.small_pairs (M := P.Am) (f := fun x y => P.pairAE x y) hCE hS0
      (fun x y => hAE P x y) (fun _ _ => le_rfl) hrow hm hm4 u v hmassX
  -- the coarse term
  obtain ⟨i₀, hi₀⟩ := hleft
  obtain ⟨x₀, hx₀⟩ := Sum.isLeft_iff.mp hi₀
  have h5 : P.Small 0 P.offset := P.small_offset F i₀ x₀ hx₀
  -- the cutoff logarithms
  have h6 : P.Small (Cl * T * E) (fun w => ∑ x, (2 * P.D.b)⁻¹ * P.logTerm x w) := by
    refine (Small.sum P (s := Finset.univ) (C := fun x => if x = x₀ then Cl * T * E else 0)
      (f := fun x w => (2 * P.D.b)⁻¹ * P.logTerm x w) hm fun x _ =>
      P.small_logTerm hCl (hlog P x) hm4 hb i₀ x₀ hx₀ u v).mono P ?_
    rw [Finset.sum_ite_eq' Finset.univ x₀, ite_eq_left (Finset.mem_univ _)]
  have htot : P.Small (Ci * T * E + Cb * Mm * T * E + CA * S * N * T * E +
      CE * S * N * T * E + 0 + Cl * T * E) P.total :=
    (((((h1.add P h2).add P h3).add P h4).add P h5).add P h6)
  have he : P.Q.jet P.Rfun (a := P.m) (fun i => i) =
      P.Q.jet P.total (a := P.m) (fun i => i) := by
    have h : P.Rfun =ᶠ[𝓝 P.p₀] P.total := by
      filter_upwards [P.Q.isOpen.mem_nhds P.Q.mem] with q hq
      exact P.Rfun_eq_total hA hAP hq
    unfold JetData.jet
    exact congrArg (fun M => M fun i => P.Q.dir i) (h.iteratedFDeriv ℝ P.m).eq_of_nhds
  rw [he]
  refine htot.2.trans ?_
  have h0 : 0 ≤ T * E := mul_nonneg hT0 hE0
  have hsum : Ci * T * E + Cb * Mm * T * E + CA * S * N * T * E +
      CE * S * N * T * E + 0 + Cl * T * E =
      (Ci + Cb * Mm + CA * S * N + CE * S * N + Cl) * (T * E) := by ring
  exact le_of_eq_of_le hsum (le_of_le_of_eq
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h0) (mul_assoc _ _ _).symm)

end Pt

end SigmaModel.ConditionalTaylor

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor

/-- The Taylor bounds of the conditional potential, P2:L2523–2536. -/
theorem ConditionalTaylor.proof : ConditionalTaylor.Stmt := by
  intro d hd c B a _ hB ha trunc
  obtain ⟨S, _, hmom⟩ := CompactForce.radial_moment (a / 2) (by positivity) 2
  set r : ℝ := min (a / 8) (1 / 16) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  let K : Consts :=
    { B := B
      a := a
      S := max 1 S
      r := r
      χ := trunc
      B_pos := hB
      a_pos := ha
      S_pos := le_max_left _ _
      r_nonneg := hr0.le
      r_le := min_le_left _ _
      r_le' := min_le_right _ _
      moment := fun R _ x => (hmom R x).trans (le_max_right _ _) }
  obtain ⟨F⟩ := funs_exist d trunc
  refine ⟨r / 16, by positivity, fun csp hcsp => ?_⟩
  refine ⟨max 10 ⌈48 * B * max 1 S⌉₊, le_max_left _ _, fun L hL hLc M M' hM hM' => ?_⟩
  obtain ⟨C, hC, hmain⟩ := Pt.main_bound (K := K) hd F hr0 hcsp hM hM' L hLc
  set BS : ℝ := B * max 1 S with hBS
  have hBS0 : 0 ≤ BS := mul_nonneg hB.le (zero_le_one.trans (le_max_left _ _))
  set Z : ℝ := 16 + 128 * BS + 128 * BS ^ 2 with hZ
  have hZ0 : 0 < Z := by positivity
  have hZ16 : 16 ≤ Z := by
    have := sq_nonneg BS
    linarith
  refine ⟨C, Z⁻¹, hC, inv_pos.mpr hZ0, inv_lt_one_of_one_lt₀ (by linarith), ?_⟩
  intro g hgL hg D hbump htr hτ hτ0 hb hprec hquad p hstep V hV E hE
  obtain ⟨hA, _, _, hAP, hsum, hpred⟩ := hprec
  have hL10 : 10 ≤ g.L := by
    rw [hgL]
    exact le_trans (le_max_left _ _) hL
  have hgrad : 48 * K.B * K.S ≤ g.L := by
    change 48 * B * max 1 S ≤ g.L
    rw [hgL]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_trans (le_max_right _ _) hL
  have hsmall : D.tests.τ * (16 + 128 * (K.B * K.S) + 128 * (K.B * K.S) ^ 2) ≤ 1 := by
    change D.tests.τ * Z ≤ 1
    have h := mul_le_mul_of_nonneg_right hτ0 hZ0.le
    rwa [inv_mul_cancel₀ hZ0.ne'] at h
  let G : Geo K d :=
    { g := g
      D := D
      V := V
      E := E
      legal := hg
      L10 := hL10
      grad := hgrad
      bump := hbump
      trunc := htr
      τ_pos := hτ
      τ_small := hsmall
      sum_one := hsum
      pred := hpred
      chartV := hV
      frame := hE }
  refine ⟨G.norm_q, G.chart_and_means, fun z m hm1 hm4 I v hI hv => ?_⟩
  let P : Pt K d :=
    { G with
      z := z
      m := m
      I := I
      v := v
      unit := hv }
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨⟨u, w⟩, hmax⟩ := Finite.exists_max fun q : Fin m × Fin m =>
    siteDist (blockLabel g (I q.1)) (blockLabel g (I q.2))
  have hdiam : Compact.diameter (blockLabel g ∘ I) ≤
      siteDist (blockLabel g (I u)) (blockLabel g (I w)) :=
    ciSup_le fun i => ciSup_le fun j => hmax (i, j)
  have h := hmain P hgL hm1 hm4 hI hb p hstep hquad.2.2.2 hA hAP u w
  have he : conditionalJet (conditionalRemainder D V E) V z I v =
      P.Q.jet P.Rfun (a := P.m) fun i => i := by
    unfold conditionalJet JetData.jet
    change iteratedFDeriv ℝ m P.Rfun P.p₀ _ = iteratedFDeriv ℝ m P.Rfun P.p₀ _
    congr 1
    funext i
    change _ = P.dir i
    unfold Pt.dir
    rcases hi : I i with y | Y
    · have hP : P.I i = .inl y := hi
      rw [hP]
    · have hP : P.I i = .inr Y := hi
      rw [hP]
  rw [he, ← Real.norm_eq_abs]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg hC.le (pow_nonneg hτ.le _)))
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hdiam)
    (neg_nonpos.mpr (show 0 ≤ r / 16 by positivity))

end SigmaModel
