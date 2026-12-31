module

public import YMFlow.M2.Statements.Heat
public import Mathlib.GroupTheory.Perm.Fin
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.heatrec: the heat recursion has a unique solution, its time sum is finite, its kernels are symmetric

`Uniq` by strong induction on the weight and induction on the time index; `Time` from the
degree invariant `Deg` of x.heatops; `Symm` by induction on the time index.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.HeatRec

variable {N : ℕ} {Fi Co : Type}

private theorem solves_heatU (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) :
    HeatRec.Solves Γ Y (heatU Γ Y) := by
  refine ⟨fun j k => Lib.Resolvent.heatU_deg_zero Γ Y j k, fun j d hd => ?_, fun j k d hd s => ?_⟩
  · rw [Lib.Resolvent.heatU_zero, if_neg (by omega)]
  · rw [Lib.Resolvent.heatU_succ, if_neg (by omega)]

private theorem eq_heatU_of_solves (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (V : ℕ → ℕ → (d : ℕ) → MKern Fi Co N d) (hV : HeatRec.Solves Γ Y V) : V = heatU Γ Y := by
  obtain ⟨h0, hk0, hrec⟩ := hV
  funext j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    have hprev : (fun i (_ : i < j) => V i) = fun i _ => heatU Γ Y i :=
      funext fun i => funext fun hi => IH i hi
    funext k
    induction k with
    | zero =>
      funext d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [h0, Lib.Resolvent.heatU_deg_zero]
      · rw [hk0 j d hd, Lib.Resolvent.heatU_zero, if_neg (by omega)]
    | succ k IHk =>
      funext d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [h0, Lib.Resolvent.heatU_deg_zero]
      · funext s
        rw [hrec j k d hd s, Lib.Resolvent.heatU_succ, if_neg (by omega), hprev, IHk]

private theorem uniq (N : ℕ) : HeatRec.Uniq N := fun _ _ Γ Y V =>
  ⟨eq_heatU_of_solves Γ Y V, fun h => h ▸ solves_heatU Γ Y⟩

private theorem time (N : ℕ) (hD : HeatOps.Deg N) : HeatRec.Time N := by
  intro Fi Co Γ Y hY j k d hj hk
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Lib.Resolvent.heatU_deg_zero Γ Y j k
  · by_contra hne
    have := (hD Fi Co Γ Y hY j k d hj hd hne).2.1
    unfold heatKmax at hk
    omega

/-! ## Symmetry -/

private theorem sym_comp {d : ℕ} (F : MKern Fi Co N d) (σ : Equiv.Perm (Fin d)) (s : Fin d → MSlot Fi Co N) :
    F.sym (s ∘ σ) = F.sym s := by
  unfold MKern.sym
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl

/-- A permutation of `Fin d` lifted to `Fin (d + 1)`, fixing `0`. -/
private theorem cons_comp_perm {X : Type} {d : ℕ} (a : X) (s : Fin d → X) (σ : Equiv.Perm (Fin d)) :
    ∃ τ : Equiv.Perm (Fin (d + 1)), (Fin.cons a (s ∘ σ) : Fin (d + 1) → X) = Fin.cons a s ∘ τ := by
  refine ⟨Equiv.Perm.decomposeFin.symm (0, σ), funext fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp [Equiv.Perm.decomposeFin_symm_apply_succ]

private theorem heatU_comp (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j k : ℕ) :
    ∀ d (σ : Equiv.Perm (Fin d)) (s : Fin d → MSlot Fi Co N),
      heatU Γ Y j k d (s ∘ σ) = heatU Γ Y j k d s := by
  induction k with
  | zero =>
    intro d σ s
    rw [Lib.Resolvent.heatU_zero]
    split_ifs
    · rfl
    · exact sym_comp _ σ s
  | succ k IH =>
    intro d σ s
    rw [Lib.Resolvent.heatU_succ, Lib.Resolvent.heatU_succ]
    split_ifs with hd
    · rfl
    · have hlap : MKern.lap Γ (heatU Γ Y j k (d + 2)) (s ∘ σ) = MKern.lap Γ (heatU Γ Y j k (d + 2)) s := by
        unfold MKern.lap MKern.trace
        congr 1
        refine tsum_congr fun t => ?_
        congr 1
        obtain ⟨τ₁, hτ₁⟩ := cons_comp_perm (Sum.inl t.2.1, t.2.2) s σ
        obtain ⟨τ₂, hτ₂⟩ := cons_comp_perm (Sum.inl t.1, t.2.2) (Fin.cons (Sum.inl t.2.1, t.2.2) s) τ₁
        unfold traceArg
        rw [hτ₁, hτ₂, IH]
      have hquad : heatQuad Γ j (fun i _ => heatU Γ Y i) k d (s ∘ σ) =
          heatQuad Γ j (fun i _ => heatU Γ Y i) k d s := by
        unfold heatQuad
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun p _ => ?_
        split_ifs
        · unfold MKern.bilin
          rw [sym_comp]
        · rfl
      rw [hlap, hquad]

private theorem substJ_comp [DecidableEq Co] (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d)
    (hF : ∀ (σ : Equiv.Perm (Fin d)) s, F (s ∘ σ) = F s) (σ : Equiv.Perm (Fin d))
    (s : Fin d → Co × LieIdx N) : F.substJ J (s ∘ σ) = F.substJ J s := by
  unfold MKern.substJ
  let E : (Fin d → Fi ⊕ Co) ≃ (Fin d → Fi ⊕ Co) :=
    { toFun := fun e => e ∘ σ
      invFun := fun e => e ∘ σ.symm
      left_inv := fun e => by funext i; simp
      right_inv := fun e => by funext i; simp }
  rw [← E.tsum_eq]
  refine tsum_congr fun e => ?_
  unfold substTerm
  congr 1
  · exact Equiv.prod_comp σ (fun i => slotS J (e i) (s i).1)
  · exact hF σ (fun i => (e i, (s i).2))

private theorem symm (N : ℕ) : HeatRec.Symm N := by
  intro Fi Co _ Γ J Y
  refine ⟨fun j k d σ s => heatU_comp Γ Y j k d σ s, fun j d σ s => ?_⟩
  unfold heatOut
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact substJ_comp J _ (fun σ' s' => heatU_comp Γ Y j k d σ' s') σ s

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M2.HeatOps.Stmt N) → _root_.YMFlow.M2.HeatRec.Stmt N :=
  fun N h => ⟨uniq N, time N h.2.2.2.2.1, symm N⟩

end YMFlow.M2.Proofs.HeatRec
