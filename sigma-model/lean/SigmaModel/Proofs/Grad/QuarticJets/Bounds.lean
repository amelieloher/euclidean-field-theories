module

public import SigmaModel.Proofs.Grad.QuarticJets.Decomposition
public import SigmaModel.Proofs.Grad.QuarticJets.JetSums
public import SigmaModel.Proofs.Compact.Force.Prediction
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Summing the quartic estimates for GradQuarticJets, P2:L2529–2536

Adapted from `SigmaModel/Proofs/Stiff/Taylor/Proof.lean` in the sigma-model
repository. The observation term and precision
pairs are summed with uniform exponential weights. The area term uses the
strength assumption and vanishes on mixed jets involving other sites.
-/

public section

namespace SigmaModel.GradQuarticJets

open SigmaModel.Compact SigmaModel.Stiff
open ConditionalTaylor (Consts Funs JetData)
open scoped Matrix Topology

namespace Pt

variable {K : Consts} {d : ℕ} (P : Pt K d)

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


/-- Quartic bounds at a block anchor, with decay between any two labels. -/
theorem anchored_bound {z : P.g.Y} {f : P.Par → ℝ} {C : ℝ} (hf : P.Q.Bd z 4 f 4 C 0)
    (hm : P.m ≤ 4) (u v : Fin P.m) :
    ‖P.Q.jet f (a := P.m) (fun i => i)‖ ≤ C * P.τ ^ (4 - P.m) *
      (Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) *
        Real.exp (-(K.r / 2) * P.dist z (P.lab u))) := by
  refine (hf.bound P.m hm _).trans ?_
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
theorem row_bound {csp B MK : ℝ} (hcsp : 0 < csp) (hB : 0 ≤ B) (hrsp : K.r ≤ csp / 8)
    (hK : ∀ x y, |P.D.incoming.K x y| ≤ B * Real.exp (-2 * csp * siteDist x y))
    (hMK : ∀ x : P.g.X, ∑ y, Real.exp (-csp * siteDist x y) ≤ MK) (x : P.g.X) :
    ∑ w, |P.Am x w| * Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index w)) ≤
      B * Real.exp (4 * K.r) * MK + 1 := by
  have hKe (w : P.g.X) : |P.D.incoming.K x w| *
      Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index w)) ≤
      B * Real.exp (4 * K.r) * Real.exp (-csp * siteDist x w) := by
    refine (mul_le_mul_of_nonneg_right (hK x w) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc B, mul_assoc B, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hd := block_distance_le P.g P.legal x w
    have hf : (0 : ℝ) ≤ siteDist x w := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hd K.r_nonneg,
      mul_le_mul_of_nonneg_right (show 2 * K.r ≤ csp by linarith) hf]
  have hgram : ∑ w, |((P.g.Q P.D.φ).transpose * P.g.Q P.D.φ) x w| *
      Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index w)) ≤ 1 := by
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
      Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index w)) ≤ B * Real.exp (4 * K.r) * MK := by
    refine (Finset.sum_le_sum fun w _ => hKe w).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hMK x) (mul_nonneg hB (Real.exp_nonneg _))
  refine le_trans (Finset.sum_le_sum fun w _ => ?_)
    (le_of_eq_of_le Finset.sum_add_distrib (add_le_add hsum hgram))
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  exact abs_add_le _ _

/-- A double sum of pair terms. -/
theorem pair_sum_bound {f : P.g.X → P.g.X → P.Par → ℝ} {M : Matrix P.g.X P.g.X ℝ} {C S N : ℝ}
    (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hf : ∀ x w, P.Q.Bd (P.g.index x) 4 (f x w) 4
      (C * Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index w))) 0)
    (hM : ∀ x w, |M x w| ≤ |P.Am x w|)
    (hrow : ∀ x, ∑ w, |P.Am x w| * Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index w)) ≤ S)
    (hm4 : P.m ≤ 4) (u v : Fin P.m)
    (hN : ∑ x, Real.exp (-(K.r / 2) * P.dist (P.g.index x) (P.lab u)) ≤ N) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∑ x, ∑ w, M x w * f x w p) P.Q.U ∧
      ‖P.Q.jet (fun p => ∑ x, ∑ w, M x w * f x w p) (a := P.m) (fun i => i)‖ ≤
        C * S * N * P.τ ^ (4 - P.m) *
          Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) := by
  set T := P.τ ^ (4 - P.m) with hT
  set E := Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) with hE
  have hτ : 0 < P.τ := P.τ_pos
  have hTE : 0 ≤ C * T * E := mul_nonneg (mul_nonneg hC (pow_nonneg hτ.le _)) (Real.exp_nonneg _)
  have hx (x : P.g.X) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∑ w, M x w * f x w p) P.Q.U ∧
      ‖P.Q.jet (fun p => ∑ w, M x w * f x w p) (a := P.m) (fun i => i)‖ ≤
        C * T * E * S * Real.exp (-(K.r / 2) * P.dist (P.g.index x) (P.lab u)) := by
    set X := Real.exp (-(K.r / 2) * P.dist (P.g.index x) (P.lab u)) with hX
    have hs (w : P.g.X) := (hf x w).smooth
    refine ⟨ContDiffOn.sum (fun w _ => contDiffOn_const.mul (hs w)), ?_⟩
    refine (norm_jet_sum_le (s := Finset.univ) (A := fun w => C * T * E * X *
      (|P.Am x w| * Real.exp (2 * K.r * P.dist (P.g.index x) (P.g.index w))))
      (fun w _ => JetData.contDiffAt_of (contDiffOn_const.mul (hs w)) P.m) fun w _ => ?_).trans ?_
    · refine (norm_jet_smul_le (JetData.contDiffAt_of (hs w) P.m)
        (P.anchored_bound (hf x w) hm4 u v) (M x w)).trans ?_
      refine (mul_le_mul_of_nonneg_right (hM x w) ?_).trans_eq ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (pow_nonneg hτ.le _))
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      · ring
    · rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hrow x)
        (mul_nonneg hTE (Real.exp_nonneg _))).trans_eq ?_
      ring
  refine ⟨ContDiffOn.sum (fun x _ => (hx x).1), ?_⟩
  refine (norm_jet_sum_le (s := Finset.univ)
    (fun x _ => JetData.contDiffAt_of (hx x).1 P.m) fun x _ => (hx x).2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hN (mul_nonneg hTE hS)).trans_eq ?_
  ring

/-- The part depending on the coarse field alone has no jet with a fine coordinate. -/
theorem small_offset (F : Funs d K.χ) (i₀ : Fin P.m) (x₀ : P.g.X) (hx₀ : P.I i₀ = .inl x₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) P.offset P.Q.U ∧ ‖P.Q.jet P.offset (a := P.m) (fun i => i)‖ ≤ 0 := by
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
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (2 * P.D.b)⁻¹ * P.logTerm x w) P.Q.U ∧
      ‖P.Q.jet (fun w => (2 * P.D.b)⁻¹ * P.logTerm x w) (a := P.m) (fun i => i)‖ ≤
        if x = x₀ then Cl * P.τ ^ (4 - P.m) *
          Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) else 0 := by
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
    refine ⟨hsm, (norm_jet_smul_le (JetData.contDiffAt_of hs P.m) hj _).trans ?_⟩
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

end Pt

end SigmaModel.GradQuarticJets
