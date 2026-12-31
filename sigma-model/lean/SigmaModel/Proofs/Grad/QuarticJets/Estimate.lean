module

public import SigmaModel.Proofs.Grad.QuarticJets.Bounds

/-!
# Mixed quartic estimate for GradQuarticJets, P2:L2529–2536

The assembly follows `SigmaModel/Proofs/Stiff/Taylor/Proof.lean` in the
sigma-model repository.
-/

public section

namespace SigmaModel.GradQuarticJets

open SigmaModel.Compact SigmaModel.Stiff
open ConditionalTaylor (Consts Funs JetData sum_block_le)
open scoped Matrix Topology

namespace Pt

variable {K : Consts} {d : ℕ}

/-- The bound of every jet of the statement, for every pair of its labels. -/
theorem main_bound (hd : 2 ≤ d) (F : Funs d K.χ) (hr : 0 < K.r) {csp M M' : ℝ} (hcsp : 0 < csp)
    (hM : 0 < M) (L : ℕ) (hrsp : K.r ≤ csp / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pt K d, P.g.L = L → 1 ≤ P.m → P.m ≤ 4 →
      (∃ i, (P.I i).isLeft) → (P.τ ^ 2)⁻¹ ≤ P.D.b → ∀ p : ℝ,
      Pred.StepRegular P.τ csp P.D.b (fun _ => M) M' p P.D.incoming.U P.D.incoming.K →
      (∀ x y, |P.D.incoming.K x y| ≤ K.B * Real.exp (-2 * csp * siteDist x y)) →
      P.Am.transpose = P.Am →
      P.Am * P.g.P P.D.φ P.D.incoming.K = (P.g.Q P.D.φ).transpose →
      ∀ u v : Fin P.m, ‖P.Q.jet P.Rfun (a := P.m) fun i => i‖ ≤
        C * P.τ ^ (4 - P.m) * Real.exp (-(K.r / 16) * P.dist (P.lab u) (P.lab v)) := by
  obtain ⟨Ci, hCi, hinc⟩ := incoming_bound hd F hr hcsp hM L hrsp
  obtain ⟨Cb, hCb, hblock⟩ := blockTerm_bd F
  obtain ⟨CA, hCA, hAA⟩ := pairAA_bd F
  obtain ⟨CE, hCE, hAE⟩ := pairAE_bd F hr
  obtain ⟨Cl, hCl, hlog⟩ := log_bd F
  obtain ⟨Mm, hMm, hmass⟩ := CompactQuartic.exp_mass (show 0 < K.r / 2 by positivity)
  obtain ⟨MK, hMK, hmassK⟩ := CompactQuartic.exp_mass hcsp
  set N : ℝ := (L + 1 : ℝ) ^ 2 * Mm with hN
  set S : ℝ := K.B * Real.exp (4 * K.r) * MK + 1 with hS
  have hN0 : 0 ≤ N := by positivity
  have hS0 : 0 ≤ S := by
    have := K.B_pos
    positivity
  refine ⟨Ci + Cb * Mm + CA * S * N + CE * S * N + Cl + 1, by positivity, ?_⟩
  intro P hPL hm1 hm4 hleft hb p hstep hK hA hAP u v
  have hτ : 0 < P.τ := P.τ_pos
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
  obtain ⟨hs1, hj1⟩ := hinc P hPL p hstep
  have h1 : ‖P.Q.jet P.incomingTerm (a := P.m) (fun i => i)‖ ≤ Ci * T * E :=
    hj1 P.m hm1 hm4 (fun i => i) u v
  have hs2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ∑ Y, P.blockTerm Y w) P.Q.U :=
    ContDiffOn.sum fun Y _ => (hblock P Y).smooth
  have h2 : ‖P.Q.jet (fun w => ∑ Y, P.blockTerm Y w) (a := P.m) (fun i => i)‖ ≤
      Cb * Mm * T * E := by
    refine (norm_jet_sum_le (s := Finset.univ)
      (fun Y _ => JetData.contDiffAt_of (hblock P Y).smooth P.m)
      fun Y _ => P.anchored_bound (hblock P Y) hm4 u v).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmassY hE0)
      (mul_nonneg hCb hT0)).trans_eq ?_
    ring
  have hrow (x : P.g.X) := P.row_bound hcsp K.B_pos.le hrsp hK (hmassK P.g.fine) x
  obtain ⟨hs3, h3⟩ :=
    P.pair_sum_bound (M := fun x y => P.Am x y / 2) (f := fun x y => P.pairAA x y) hCA hS0
      (fun x y => hAA P x y) (fun x y => by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        exact half_le_self (abs_nonneg _)) hrow hm4 u v hmassX
  obtain ⟨hs4, h4⟩ :=
    P.pair_sum_bound (M := P.Am) (f := fun x y => P.pairAE x y) hCE hS0
      (fun x y => hAE P x y) (fun _ _ => le_rfl) hrow hm4 u v hmassX
  obtain ⟨i₀, hi₀⟩ := hleft
  obtain ⟨x₀, hx₀⟩ := Sum.isLeft_iff.mp hi₀
  obtain ⟨hs5, h5⟩ := P.small_offset F i₀ x₀ hx₀
  have hlogsite (x : P.g.X) := P.small_logTerm hCl (hlog P x) hm4 hb i₀ x₀ hx₀ u v
  have hs6 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w => ∑ x, (2 * P.D.b)⁻¹ * P.logTerm x w) P.Q.U :=
    ContDiffOn.sum fun x _ => (hlogsite x).1
  have h6 : ‖P.Q.jet (fun w => ∑ x, (2 * P.D.b)⁻¹ * P.logTerm x w)
      (a := P.m) (fun i => i)‖ ≤ Cl * T * E := by
    refine (norm_jet_sum_le (s := Finset.univ)
      (fun x _ => JetData.contDiffAt_of (hlogsite x).1 P.m) fun x _ => (hlogsite x).2).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ x₀, ite_eq_left (Finset.mem_univ _)]
  have s1 := JetData.contDiffAt_of hs1 P.m
  have s2 := JetData.contDiffAt_of hs2 P.m
  have s3 := JetData.contDiffAt_of hs3 P.m
  have s4 := JetData.contDiffAt_of hs4 P.m
  have s5 := JetData.contDiffAt_of hs5 P.m
  have s6 := JetData.contDiffAt_of hs6 P.m
  have ht2 := norm_jet_add_le s1 s2 h1 h2
  have ht3 := norm_jet_add_le (s1.add s2) s3 ht2 h3
  have ht4 := norm_jet_add_le ((s1.add s2).add s3) s4 ht3 h4
  have ht5 := norm_jet_add_le (((s1.add s2).add s3).add s4) s5 ht4 h5
  have htot := norm_jet_add_le ((((s1.add s2).add s3).add s4).add s5) s6 ht5 h6
  have he : P.Q.jet P.Rfun (a := P.m) (fun i => i) =
      P.Q.jet P.total (a := P.m) (fun i => i) := by
    have h : P.Rfun =ᶠ[𝓝 P.p₀] P.total := by
      filter_upwards [P.Q.isOpen.mem_nhds P.Q.mem] with q hq
      exact P.Rfun_eq_total hA hAP hq
    unfold JetData.jet
    exact congrArg (fun M => M fun i => P.Q.dir i) (h.iteratedFDeriv ℝ P.m).eq_of_nhds
  rw [he]
  refine htot.trans ?_
  have h0 : 0 ≤ T * E := mul_nonneg hT0 hE0
  have hsum : Ci * T * E + Cb * Mm * T * E + CA * S * N * T * E +
      CE * S * N * T * E + 0 + Cl * T * E =
      (Ci + Cb * Mm + CA * S * N + CE * S * N + Cl) * (T * E) := by ring
  exact le_of_eq_of_le hsum (le_of_le_of_eq
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h0) (mul_assoc _ _ _).symm)

end Pt

end SigmaModel.GradQuarticJets
