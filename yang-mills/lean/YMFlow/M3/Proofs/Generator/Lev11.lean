module

public import YMFlow.M3.Proofs.Generator.Lev10

/-!
# l.generator, helper: the solution of the problem at `t = 0` on the coarse lattice
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {T T' : Type}

/-- A family of symbols, uniformly in the radius. -/
abbrev SymF {ι : Type} (ℓ : ι → ℝ) (e : ℝ) (c : ℕ) (f : ι → Fam N T T') : Prop :=
  Sym (fun p : ι × T × T' × LieIdx N × LieIdx N => ℓ p.1) e c fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

section Level

variable {ι : Type} {ℓ : ι → ℝ} {cc : ℕ} {eh : ℝ} {G c : ι → Fam N Dir Dir} {n h : ι → Fam N Unit Dir}
  {K0 : Link ℤ → Link ℤ → LieEnd N}

/-- The sums of `h` against smooth functions. -/
theorem cv_h (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (sh : SymF ℓ eh cc h) (hd : ∀ i, Lib.Resolvent.pp (kk lkP lkL (h i)) (DD0 N) = 0)
    (he : eh = -5 ∨ -4 ≤ eh) :
    Cv (fun p : Ix ι N => ℓ p.1) eh (cc + 1) o1 (fun p x => ct p.2 x * fL h p.1 x) := by
  have sh' : Sym (fun p : Ix ι N => ℓ p.1) eh cc (fL h) :=
    sh.comp fun p : Ix ι N => (p.1, (), p.2.1, p.2.2.2.1, p.2.2.2.2.1)
  rcases he with rfl | he
  · have h1 : Sym (fun p : (ι × LieIdx N × LieIdx N) × Dir => ℓ p.1.1) (-5) cc (fun p => h p.1.1 () p.2 p.1.2.1 p.1.2.2) :=
      sh.comp fun p : (ι × LieIdx N × LieIdx N) × Dir => (p.1.1, (), p.2, p.1.2.1, p.1.2.2)
    obtain ⟨K, hK, hb⟩ := zero_sum (ι := ι × LieIdx N × LieIdx N) (ℓ := fun p => ℓ p.1)
      (h := fun p j => h p.1 () j p.2.1 p.2.2) (fun p => hℓ p.1) h1 fun p u => by
        have h2 := congrFun (congrFun (congrFun (congrFun (hd p.1) u) 0) p.2.1) p.2.2
        rw [mul_DD0, Matrix.sum_apply] at h2
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h2
        show _ = h p.1 () j p.2.1 p.2.2 (lkP.pos u - lkL.pos (0 - unit j, j)) - h p.1 () j p.2.1 p.2.2 (lkP.pos u - lkL.pos (0, j))
        have a1 : lkP.pos u - lkL.pos (0 - unit j, j) = ptR u + hf j := by
          rw [disp_eq]
          dsimp only
          rw [zero_sub, sub_neg_eq_add, YMFlow.Lib.Misc.ptR_add, ptR_unit, ← hf_add]; abel
        have a2 : lkP.pos u - lkL.pos (0, j) = ptR u - hf j := by
          rw [disp_eq]
          dsimp only
          rw [sub_zero, sub_eq_add_neg]
        rw [a1, a2]
    refine Sym.cv_zero (fun p => hℓ p.1) sh' norm_o1 (χ := fun p => ct p.2) (fun p x => abs_ct_le _ _) hK fun p l => ?_
    have := hb (p.1, p.2.2.2.1, p.2.2.2.2.1) p.2.1 l
    simp only [sub_eq_add_neg] at this
    exact this
  · exact sh'.cv (fun p => hℓ p.1) he norm_o1 (χ := fun p => ct p.2) fun p x => abs_ct_le _ _

/-- The limit of the truncated solutions, corrected by affine functions. -/
theorem lim_m (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (sG : SymF ℓ (-2) cc G) (sn : SymF ℓ (-3) cc n) (sc : SymF ℓ (eh + 1) cc c)
    (sh : SymF ℓ eh cc h) (hd : ∀ i, Lib.Resolvent.pp (kk lkP lkL (h i)) (DD0 N) = 0) (he : eh = -5 ∨ -4 ≤ eh) (he1 : eh < -2 ∨ eh = -1) :
    ∃ m : ι → Fam N Unit Dir, SymF ℓ (eh + 2) (cc + 1 + cc + 1) m ∧
      ∃ (A : ι → ℕ → Dir → LieIdx N → LieIdx N → ℝ) (B : ι → ℕ → Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ),
        (eh < -2 → A = 0 ∧ B = 0) ∧
        (∀ i x e α β, Tendsto (fun L => (mT (G i) (c i) (n i) (h i) L - kk lkP lkL (aff (A i L) (B i L))) x e α β) atTop
          (𝓝 (kk lkP lkL (m i) x e α β))) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ i x e α β L, |(mT (G i) (c i) (n i) (h i) L - kk lkP lkL (aff (A i L) (B i L))) x e α β| ≤
          K * (1 + ‖lkP.pos x - lkL.pos e‖) ^ (eh + 2) * Lg (ℓ i) (1 + ‖lkP.pos x - lkL.pos e‖) ^ (cc + 1 + cc + 1) := by
  have he5 : -5 ≤ eh := by rcases he with rfl | he <;> linarith
  have tR : ∀ {e : ℝ} {f : ι → Fam N Dir Dir}, SymF ℓ e cc f → Sym (fun p : Ix ι N => ℓ p.1) e cc (fR f) := fun s =>
    s.comp fun p : Ix ι N => (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
  have tl : ∀ {e : ℝ} {f : ι → Fam N Unit Dir}, SymF ℓ e cc f → Sym (fun p : Ix ι N => ℓ p.1) e cc (fL f) := fun s =>
    s.comp fun p : Ix ι N => (p.1, (), p.2.1, p.2.2.2.1, p.2.2.2.2.1)
  have e1 : eh + 1 + -3 + 4 = eh + 2 := by ring
  have e2 : -2 + eh + 4 = eh + 2 := by ring
  have hS : eh + 2 < 0 ∨ eh + 2 = 1 := by
    rcases he1 with h | h
    · left; linarith
    · right; linarith
  have c1 := conv_ker hℓ (tR sc) (tl sn) (by linarith)
    ((tl sn).cv (fun p => hℓ p.1) (by norm_num) norm_o1 (χ := fun p => ct p.2) fun p x => abs_ct_le _ _) (by rwa [e1])
  have c2 := conv_ker hℓ (tR sG) (tl sh) (by norm_num) (cv_h hℓ sh hd he) (by rwa [e2])
  rw [e1] at c1
  rw [e2] at c2
  obtain ⟨m, hm, A, B, hAB, hl, K, hK, hb⟩ := c1
  obtain ⟨m', hm', A', B', hAB', hl', K', hK', hb'⟩ := c2
  have e0 : ∀ i L, mT (G i) (c i) (n i) (h i) L - kk lkP lkL (aff ((A + A') i L) ((B + B') i L)) =
      (Lib.Resolvent.pp (tP (n i) L) (tL (c i) L) - kk lkP lkL (aff (A i L) (B i L))) +
        (Lib.Resolvent.pp (tP (h i) L) (tL (G i) L) - kk lkP lkL (aff (A' i L) (B' i L))) := fun i L => by
    have : kk lkP lkL (aff ((A + A') i L) ((B + B') i L)) =
        kk lkP lkL (aff (A i L) (B i L)) + kk lkP lkL (aff (A' i L) (B' i L)) := by
      funext x e α β
      show (A i L _ α β + A' i L _ α β) + (B i L _ α β _ + B' i L _ α β _) = (_ + _) + (_ + _)
      exact add_add_add_comm _ _ _ _
    rw [this, mT]; abel
  refine ⟨fun i τ l α β x => m i τ l α β x + m' i τ l α β x, hm.add hm', A + A', B + B', fun hs => ?_, fun i x e α β => ?_,
    K + K', by positivity, fun i x e α β L => ?_⟩
  · obtain ⟨h1, h2⟩ := hAB (by linarith)
    obtain ⟨h3, h4⟩ := hAB' (by linarith)
    rw [h1, h2, h3, h4]; exact ⟨add_zero _, add_zero _⟩
  · simp only [e0]
    exact (hl i x e α β).add (hl' i x e α β)
  · rw [e0]
    refine (abs_add_le _ _).trans ((add_le_add (hb i x e α β L) (hb' i x e α β L)).trans (le_of_eq (by ring)))

end Level

end YMFlow.M3.Proofs.Generator
