module

public import YMFlow.M3.Proofs.Reduction.Cx

/-!
# l.reduction, helper: the algebra of the lines over `T3`

Lines are matrices over `T3` indexed by labels. The cutoff by a function of the displacement (`cut`), sums,
transposes and products of covariant lines are covariant (`C2`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {A B C : Type}

/-- The cutoff of a line by a function of the displacement. -/
def cut (dA : SiteData A) (dB : SiteData B) (ψ : (Dir → ℝ) → ℝ) (f : A × LieIdx N → B × LieIdx N → Lib.Ward.T3) :
    A × LieIdx N → B × LieIdx N → Lib.Ward.T3 := fun p q => ψ (dA.pos p.1 - dB.pos q.1) • f p q

theorem tl_cutoff (dA : SiteData A) (dB : SiteData B) (ψ : (Dir → ℝ) → ℝ) (F : TKer N A B) :
    Lib.Ward.tl (F.cutoff dA dB ψ).lab = cut dA dB ψ (Lib.Ward.tl F.lab) := rfl

theorem tw_smul (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (F : LieIdx N → Lib.Ward.T3) (c : ℝ) (r : LieIdx N) :
    Lib.Ward.tw X u y (fun a => c • F a) r = c • Lib.Ward.tw X u y F r := by
  simp only [tw_def, Finset.smul_sum, mul_smul_comm]

theorem tw_add (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (F G : LieIdx N → Lib.Ward.T3) (r : LieIdx N) :
    Lib.Ward.tw X u y (fun a => F a + G a) r = Lib.Ward.tw X u y F r + Lib.Ward.tw X u y G r := by
  simp only [tw_def, mul_add, Finset.sum_add_distrib]

theorem tw_neg (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (F : LieIdx N → Lib.Ward.T3) (r : LieIdx N) :
    Lib.Ward.tw X u y (fun a => -F a) r = -Lib.Ward.tw X u y F r := by
  simp only [tw_def, mul_neg, Finset.sum_neg_distrib]

variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C}

theorem C2.cut (hA : ∀ u s, dA.pos (dA.shift u s) = dA.pos s + ptR u)
    (hB : ∀ u s, dB.pos (dB.shift u s) = dB.pos s + ptR u) {f : A × LieIdx N → B × LieIdx N → Lib.Ward.T3}
    (h : Lib.Ward.C2 X dA dB f) (ψ : (Dir → ℝ) → ℝ) : Lib.Ward.C2 X dA dB (cut dA dB ψ f) := fun u s s' r r' => by
  simp only [Reduction.cut]
  rw [hA, hB, h u s s' r r', add_sub_add_right_eq_sub]
  simp only [tw_smul]

theorem C2.add {f g : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} (hf : Lib.Ward.C2 X dA dB f) (hg : Lib.Ward.C2 X dA dB g) :
    Lib.Ward.C2 X dA dB (fun p q => f p q + g p q) := fun u s s' r r' => by
  show f _ _ + g _ _ = _
  rw [hf, hg]; simp only [tw_add]

theorem C2.neg {f : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} (hf : Lib.Ward.C2 X dA dB f) :
    Lib.Ward.C2 X dA dB (fun p q => -f p q) := fun u s s' r r' => by
  show -f _ _ = _
  rw [hf]; simp only [tw_neg]

theorem C2.sub {f g : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} (hf : Lib.Ward.C2 X dA dB f) (hg : Lib.Ward.C2 X dA dB g) :
    Lib.Ward.C2 X dA dB (fun p q => f p q - g p q) := by
  simpa only [sub_eq_add_neg] using (C2.add hf) (C2.neg hg)

theorem C2.mm (hb : ∀ u, Function.Bijective (dB.shift u)) {f : A × LieIdx N → B × LieIdx N → Lib.Ward.T3}
    {g : B × LieIdx N → C × LieIdx N → Lib.Ward.T3} (hf : Lib.Ward.C2 X dA dB f) (hg : Lib.Ward.C2 X dB dC g)
    (hs : ∀ p q, Lib.Ward.Sm fun m => f p m * g m q) : Lib.Ward.C2 X dA dC (Lib.Ward.mm f g) := fun u s s'' r r'' => by
  set e : B × LieIdx N ≃ B × LieIdx N := Equiv.ofBijective (fun m => (dB.shift u m.1, m.2))
    ⟨fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext ((hb u).1 h.1) h.2, fun m =>
      let ⟨s', hs'⟩ := (hb u).2 m.1; ⟨(s', m.2), Prod.ext hs' rfl⟩⟩ with he
  have h1 : Lib.Ward.mm f g (dA.shift u s, r) (dC.shift u s'', r'') =
      ∑' m : B × LieIdx N, f (dA.shift u s, r) (e m) * g (e m) (dC.shift u s'', r'') :=
    (e.tsum_eq (fun m => f (dA.shift u s, r) m * g m (dC.shift u s'', r''))).symm
  have hsm : Lib.Ward.Sm fun m : B × LieIdx N => f (dA.shift u s, r) (e m) * g (e m) (dC.shift u s'', r'') :=
    (hs _ _).comp_inj e.injective
  -- the summand after the covariance
  have h2 : ∀ m : B × LieIdx N, f (dA.shift u s, r) (e m) * g (e m) (dC.shift u s'', r'') =
      Lib.Ward.tw X u (dB.pos m.1) (fun b => Lib.Ward.tw X u (dA.pos s) (fun a => f (s, a) (m.1, b)) r) m.2 *
        Lib.Ward.tw X u (dB.pos m.1) (fun b => Lib.Ward.tw X u (dC.pos s'') (fun c => g (m.1, b) (s'', c)) r'') m.2 := fun m => by
    show f (dA.shift u s, r) (dB.shift u m.1, m.2) * g (dB.shift u m.1, m.2) (dC.shift u s'', r'') = _
    rw [hf, hg, Lib.Ward.tw_comm]
  have hs2 : ∀ a c, Lib.Ward.Sm fun m : B × LieIdx N => f (s, a) m * g m (s'', c) := fun a c => hs _ _
  have ex : ∀ m : B × LieIdx N, Lib.Ward.tw X u (dA.pos s) (fun a => f (s, a) m) r * Lib.Ward.tw X u (dC.pos s'') (fun c => g m (s'', c)) r'' =
      ∑ a, ∑ c, Lib.Ward.eM X u (dA.pos s) a r * Lib.Ward.eM X u (dC.pos s'') c r'' * (f (s, a) m * g m (s'', c)) := fun m => by
    simp only [tw_def, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have hP : Lib.Ward.Sm fun m : B × LieIdx N => Lib.Ward.tw X u (dA.pos s) (fun a => f (s, a) m) r *
      Lib.Ward.tw X u (dC.pos s'') (fun c => g m (s'', c)) r'' := by
    rw [show (fun m : B × LieIdx N => Lib.Ward.tw X u (dA.pos s) (fun a => f (s, a) m) r *
      Lib.Ward.tw X u (dC.pos s'') (fun c => g m (s'', c)) r'') = _ from funext ex]
    exact Lib.Ward.Sm.finset_sum _ fun a _ => Lib.Ward.Sm.finset_sum _ fun c _ => (hs2 a c).mul_left _
  rw [h1, (Lib.Ward.tsum_col hsm).2]
  simp only [h2, tw_pair]
  rw [← (Lib.Ward.tsum_col hP).2, tsum_congr ex,
    Summable.tsum_finsetSum fun a _ => (Lib.Ward.Sm.finset_sum _ fun c _ => (hs2 a c).mul_left _).summable]
  simp only [tw_def, Lib.Ward.mm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum fun c _ => ((hs2 a c).mul_left _).summable]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(hs2 a c).summable.tsum_mul_left]
  ring

end YMFlow.M3.Proofs.Reduction
