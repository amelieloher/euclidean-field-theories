module

public import YMFlow.M3.Proofs.Retained.PairJ
public import YMFlow.M3.Proofs.Retained.WRot
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Ward.RAA1
public import YMFlow.Lib.Ward.RAD1

/-!
# x.retained, stage C6: the bundle of the joint space from l.image

`jb_fw`: by l.image the actions are stationary along `U^{(t)}` and `Q` maps `U^{(t/b²)}` to `U^{(t)}`; so the vertices of the joint space are those of
a space of fields. `act_one`, `haarZ_one`: the first derivatives of `W₁ - log(J/J(0))` at `Ũ^{(t)}` vanish.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding rJ hJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁)
  (H : HaarChart N)

theorem stat_fine (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) : StatEv W1.toLocalTerms (fineX K.b X) := by
  obtain ⟨t₀, ht₀, h⟩ := hI
  exact statEv_fine K X ht₀ fun t ht e Y => (h X hX t ht).2 _ _ W1 e Y

/-- **The bundle of the joint space.** -/
theorem jb_fw (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) : JB K W0 W1 H X := by
  have s0 := stat_fine K W0 hI hX
  have s1 := stat_fine K W1 hI hX
  obtain ⟨t₀, ht₀, h⟩ := hI
  obtain ⟨τ, hτ⟩ := cpTau_exists K X ht₀ fun t ht => (h X hX t ht).1
  have hc : YMFlow.Lib.Ward.Cel (jointLinkSites K.b) (c0J K.b) := fun s => by
    obtain ⟨⟨u, p⟩, hp⟩ := (cell_joint (N := N) (YMFlow.Lib.Misc.K_b_pos K)).bij.2 s
    exact ⟨u, p, hp⟩
  exact jb_of_fsp K W0 W1 H X (fsp_joint K X W0 W1 H hτ s0 s1) hc (ofS_joint K X W0 W1 H hτ)

/-- The first derivatives of `W₁` at `Ũ^{(t)}` vanish. -/
theorem act_one (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) (is : Fin 1 → FLab N) (n : ℕ) :
    taylorCoeff n (fun t => actionDerivZ W1.toLocalTerms (magTilde K.b X t) (lk is) (bs is)) = 0 := by
  have e : (fun t => actionDerivZ W1.toLocalTerms (magTilde K.b X t) (lk is) (bs is)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [stat_fine K W1 hI hX] with t ht
    rw [act_fine]
    have h := transDerivW_one W1.toLocalTerms (fineX K.b X) t ht (lk is 0) (matAct (rJ K X t (.inl (lk is 0))) (bs is 0))
    rw [← h]
    have e1 : lk is = fun _ => lk is 0 := funext fun r => by rw [Subsingleton.elim r 0]
    have e2 : (fun r => matAct (rJ K X t (.inl (lk is r))) (bs is r)) = fun _ => matAct (rJ K X t (.inl (lk is 0))) (bs is 0) := funext fun r => by
      rw [Subsingleton.elim r 0]
    rw [e2]
    exact congrArg (fun es => transDerivW W1.toLocalTerms (fineX K.b X) t es fun _ => matAct (rJ K X t (.inl (lk is 0))) (bs is 0)) e1
  rw [YMFlow.Lib.Misc.taylorCoeff_congr e, YMFlow.Lib.Taylor.taylorCoeff_zero_fun]

theorem haarZ_one (n : ℕ) (is : Fin 1 → FLab N) : haarZ H n is = 0 := by
  unfold haarZ
  split_ifs
  swap
  · rfl
  have e : negLogHaarZ H = negLogHaar H (0 : Lie N) 0 := funext fun A => tsum_congr fun e => by
    have h := congrFun (trA_zero_t (0 : Lie N) A) e
    exact congrArg (logUpsilonNeg H) h.symm
  have e1 : lk is = fun _ => lk is 0 := funext fun r => by rw [Subsingleton.elim r 0]
  have e2 : bs is = fun _ => bs is 0 := funext fun r => by rw [Subsingleton.elim r 0]
  rw [e, e1, e2]
  exact YMFlow.Lib.Ward.dirDeriv_negLogHaar H 0 0 (lk is 0) (bs is 0)

end YMFlow.M3.Proofs.Retained
