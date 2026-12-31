module

public import YMFlow.M3.Proofs.Ends.Trans

/-!
# l.ends, helper: the vertices of the joint space as vertices of `GOk`
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (dD)

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {τ : ℝ}

theorem allL_perm {l l' : List (JLab N)} (h : l.Perm l') : AllL l ↔ AllL l' :=
  ⟨fun q i hi => q i (h.mem_iff.2 hi), fun q i hi => q i (h.mem_iff.1 hi)⟩

/-- **The vertices of `Φ` do not depend on the order of their slots.** -/
theorem phV_perm (hτ : CpTau K X τ) {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (cfg : Fin (m + 1) → JLab N) :
    phV K X W0 (fun r => cfg (σ r)) = phV K X W0 cfg := by
  have hp : (List.ofFn fun r => cfg (σ r)).Perm (List.ofFn cfg) := Equiv.Perm.ofFn_comp_perm σ cfg
  have hF := frg_cp K X hτ.pos hτ.fl
  refine (jointPhiVert_split K X W0 hτ.pos hτ.fl _).trans (Eq.trans ?_ (jointPhiVert_split K X W0 hτ.pos hτ.fl cfg).symm)
  refine congrArg₂ (· + ·) (congrArg tT (funext fun t => ?_)) (tT_congr (hF.ev_lt.mono fun t ht => ?_))
  · unfold emb
    by_cases q : AllL (List.ofFn cfg)
    · rw [if_pos q, if_pos ((allL_perm hp).2 q)]
      exact PhL_perm _ _ (hp.map toF) t
    · rw [if_neg q, if_neg fun q' => q ((allL_perm hp).1 q')]
  · exact tsum_congr fun p => YMFlow.Lib.Taylor.dD_perm _ (hp.map dL) 0 (hF.smL_term p ht _ _)

variable (K X) in
/-- The fourth derivative of `Φ` with its slots in two pairs. -/
@[expose] def phQ (x : Fin 2 ⊕ Fin 2 → JLab N) : T3 := phV K X W0 ![x (.inl 0), x (.inl 1), x (.inr 0), x (.inr 1)]

theorem phQ_eq (x : Fin 2 ⊕ Fin 2 → JLab N) : phQ K X W0 x = phV K X W0 fun r : Fin 4 => x (finSumFinEquiv (m := 2) (n := 2) |>.symm r) :=
  congrArg _ (funext fun r => by fin_cases r <;> rfl)

theorem phQ_perm (hτ : CpTau K X τ) (σ : Equiv.Perm (Fin 2 ⊕ Fin 2)) (x : Fin 2 ⊕ Fin 2 → JLab N) :
    phQ K X W0 (fun r => x (σ r)) = phQ K X W0 x := by
  rw [phQ_eq, phQ_eq]
  have h := phV_perm W0 hτ (m := 3) ((finSumFinEquiv (m := 2) (n := 2)).symm.trans (σ.trans finSumFinEquiv)) fun r : Fin 4 => x (finSumFinEquiv.symm r)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) h
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

variable (K) in
theorem stJ : StOk N (jointLinkSites K.b) (jCellPt K.b) := stOk_joint (YMFlow.Lib.Misc.K_b_pos K)

theorem phV_vx (m : ℕ) : Vx X (jointLinkSites K.b) fun x : Fin (m + 1) → JLab N => phV K X W0 x :=
  Vx.of_vok (vok_jointPhiVert K X W0 m) (stJ K).ok (stJ K).fc

theorem phQ_vx : Vx X (jointLinkSites K.b) (phQ K X W0) := by
  rw [show phQ K X W0 = _ from funext (phQ_eq W0)]
  exact (phV_vx W0 3).equiv (finSumFinEquiv (m := 2) (n := 2)).symm

theorem wV_vx (m : ℕ) : Vx X (jointLinkSites K.b) fun x : Fin (m + 1) → JLab N => wV K X W1 H x :=
  Vx.of_vok (vok_jointWVert X H K W1 m) (stJ K).ok (stJ K).fc

end YMFlow.M3.Proofs.Ends
