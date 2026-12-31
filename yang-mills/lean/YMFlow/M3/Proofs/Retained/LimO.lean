module

public import YMFlow.M3.Proofs.Retained.WT
public import YMFlow.M3.Proofs.Retained.WZ
public import YMFlow.M3.Proofs.Retained.JBF
public import YMFlow.M3.Proofs.Retained.LimE
public import YMFlow.M3.Proofs.Retained.TorN

/-!
# x.retained, stage W4: the limits of the derivatives of the one-loop coefficient

`w1_lim`, `w2_lim`: the first derivatives of the density vanish in the limit, the second derivatives tend to `wZ2`. `lim_o1`, `lim_o2`: the limits of
the first and second derivatives of `F₁` along the coarse lines.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

/-- The class `VL` of one slot. -/
theorem VL.gro {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} {S : Sys L I J} {V : ∀ m, (Fin 1 → J m) → T3} {V' : (Fin 1 → I) → T3} (h : VL S V V') :
    GroL S (fun m a => V m ![a]) fun a => V' ![a] where
  bd θ hθ := by
    obtain ⟨κ, hκ, h1⟩ := h.bd0
    obtain ⟨C, hC, h2⟩ := h1 θ hθ
    refine ⟨C, hC, h2.mono fun m hm a => (hm ![a]).trans (exp_drop hC (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => dT_nonneg _ _ _ _ _)))⟩
  lim a := by
    refine (h.lim ![a]).congr fun m => congrArg (V m) (funext fun r => ?_)
    rw [Subsingleton.elim r 0]; rfl

section Vert

variable {N : ℕ} {ε c c' : ℝ} {Cj Cj' : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {W1 : LocalAction N c' Cj'} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {ρ : ℝ} {X : Lie N} (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (O : LgOk N ρ)
  (hX : ‖X‖ = 1) (hI : M2.Image.Stmt N ε K)
  (hcc : ∀ m, ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) (cc m (s • A m)) = gam K UT A m s)
  (hA : ∀ θ, 0 < θ → CLine h.hL θ A fun ℓ => crd (magA1 X) ℓ) (hu : ulim UZ (fun ℓ => crd (magA1 X) ℓ) = uA (aT K.b X))

include H O hX hcc hA hu

include hI in
/-- **The first derivatives of the density vanish in the limit.** -/
theorem w1_lim : GroL (jSys K h.hL) (fun m => w1J H K W1 (cc m) (A m)) fun _ => 0 := by
  have hv := WV_VL (W1 := W1) (d := 1) h H hA O hcc (by norm_num) one_pos (V' := fun _ => 0) (fun _ _ _ => rfl) fun js _ => T3.ext fun n => by
    show (0 : ℝ) = wPhZ H W1 _ (n : ℕ) js
    unfold wPhZ
    rw [hu, act_A1 K hX W1.toLocalTerms (Nat.lt_succ_iff.1 n.2), act_one K W1 hI hX, haarZ_one, add_zero]
  have e : (fun m => w1J H K W1 (cc m) (A m)) = fun m a => WV H K W1 (cc m) (A m) ![a] := funext fun m => funext fun a => by
    unfold w1J WV
    refine congrArg tT (funext fun s => ?_)
    rw [iteratedFDeriv_one_apply]; rfl
  rw [e]
  exact hv.gro

/-- **The second derivatives of the density.** -/
theorem w2_lim : KerL (jSys K h.hL) (fun m => w2J H K W1 (cc m) (A m)) fun b a => wZ2 K X W1 H a b := by
  have hv := WV_VL (W1 := W1) (d := 2) h H hA O hcc (by norm_num) two_pos (V' := fun is => wZ2 K X W1 H (is 0) (is 1)) (fun is r₀ hr => ?_)
    fun js hj => ?_
  · have e : (fun m => w2J H K W1 (cc m) (A m)) = fun m b a => WV H K W1 (cc m) (A m) fun r => ![b, a] (Equiv.swap 0 1 r) :=
      funext fun m => funext fun b => funext fun a => by
        unfold w2J WV
        refine congrArg tT (funext fun s => (D2_it _ _ _ _).trans (congrArg _ (funext fun r => ?_)))
        fin_cases r <;> rfl
    rw [e]
    exact (hv.perm (Equiv.swap 0 1)).ker
  · have q : ∀ a b : JLab N, ¬ Fr K.b a ∨ ¬ Fr K.b b → wZ2 K X W1 H a b = 0 := fun a b q => by
      obtain ⟨e | f, α⟩ := a <;> obtain ⟨e' | f', α'⟩ := b
      · refine if_pos (q.imp (fun q => ?_) fun q => ?_) <;> by_contra ht
        · exact q ⟨(e, α), ht, rfl⟩
        · exact q ⟨(e', α'), ht, rfl⟩
      all_goals rfl
    refine q _ _ ?_
    fin_cases r₀
    · exact Or.inl hr
    · exact Or.inr hr
  · have e1 : wZ2 K X W1 H (.inl (js 0).1, (js 0).2) (.inl (js 1).1, (js 1).2) = _ := if_neg (not_or.2 ⟨hj 0, hj 1⟩)
    have e2 : ![js 0, js 1] = js := funext fun r => by fin_cases r <;> rfl
    refine e1.trans (T3.ext fun n => ?_)
    show taylorCoeff n (fun t => actionDerivZ W1.toLocalTerms (magTilde K.b X t) (lk ![js 0, js 1]) (bs ![js 0, js 1])) + haarZ H n ![js 0, js 1] =
      wPhZ H W1 _ (n : ℕ) js
    unfold wPhZ
    rw [hu, act_A1 K hX W1.toLocalTerms (Nat.lt_succ_iff.1 n.2), e2]

end Vert

end YMFlow.M3.Proofs.Retained
