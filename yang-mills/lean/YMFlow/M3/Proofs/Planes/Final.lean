module

public import YMFlow.M3.Proofs.Planes.SigSym
public import YMFlow.M3.Proofs.Planes.Avg
public import YMFlow.Lib.Series.XT1

/-!
# l.planes, helper: the two traces of the variation

`δ𝒢 = χ_R(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*)` and `δ𝒩 = χ_R𝒩̇` have the coefficients `0, 0, ·` (`dG_coef`, `dN_coef`) and vanish
outside a box (`dG_supp`, `dN_supp`), so the traces are finite sums. At `t²` the first trace is
`Σ Σ^{[0]}·δ𝒢^{[2]}`, the second `Σ δ𝒩^{[2]}·𝒴^{[0]}`; `Σ^{[0]}`, `𝒴^{[0]}` are invariant under the permutations
of the axes (helper `SigSym`), and the averages of `δ𝒢^{[2]}`, `δ𝒩^{[2]}` over the six permutations of `Avg`
vanish (`Pq_avg`, `sg_avg`). So both traces vanish (`tsum_avg`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Planes

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The varied line kernel `𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*`. -/
def KG (X : Lie N) : TKer N (Link ℤ) (Link ℤ) :=
  M3.GdotKer X + (Dker0 X).mul (MdotKer X) + (MdotKer X).adj.mul (Dker0 X).adj

/-- `δ𝒢 = χ_R(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*)`. -/
def dGk (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) : TKer N (Link ℤ) (Link ℤ) :=
  (KG X).cutoff linkSites linkSites (chiR χ R)

/-- `δ𝒩 = χ_R𝒩̇`. -/
def dNk (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) : TKer N (Pt ℤ) (Link ℤ) :=
  (M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)

/-- The clause of l.polygen on the frames of `-𝒟ℳ̇ - ℳ̇*𝒟*`. -/
def PGc (X : Lie N) : Prop :=
  ∀ (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N),
    taylorCoeff j (fun t => (-((Dker0 X).mul (MdotKer X)) - (MdotKer X).adj.mul (Dker0 X).adj).frame X
        linkSites linkSites t e e' α β) =
      taylorCoeff j (fun t => M3.polygenRHS X t e.2 e'.2 (midpt e - midpt e') α β)

/-! ## Coefficients and support -/

theorem dG_entry (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (m : Fin 3) (k k' : FLab N) :
    (dGk X χ R).labFF m k k' = chiR χ R (midpt k.1 - midpt k'.1) * KG X m k.1 k'.1 k.2 k'.2 := rfl

theorem dN_entry (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (m : Fin 3) (φ : GLab N) (k : FLab N) :
    (dNk X χ R).labGF m φ k = chiR χ R (ptR φ.1 - midpt k.1) * M3.NdotKer X m φ.1 k.1 φ.2 k.2 := rfl

theorem dG_coef (X : Lie N) (hP : PGc X) (χ : ℝ → ℝ) (R : ℝ) (m : Fin 3) (k k' : FLab N) :
    (dGk X χ R).labFF m k k' = if (m : ℕ) = 2 then chiR χ R (midpt k.1 - midpt k'.1) *
      Pq k.1.2 k'.1.2 (midpt k.1 - midpt k'.1) * (adMat X * adMat X) k.2 k'.2 else 0 := by
  rw [dG_entry, KG, K_coef X hP]
  split_ifs <;> simp [Matrix.smul_apply, mul_assoc]

theorem dN_coef (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (m : Fin 3) (φ : GLab N) (k : FLab N) :
    (dNk X χ R).labGF m φ k = if (m : ℕ) = 2 then chiR χ R (ptR φ.1 - midpt k.1) *
      ((qfrak (ptR φ.1 - ptR k.1.tgt) - qfrak (ptR φ.1 - ptR k.1.1)) / (192 * Real.pi ^ 2)) *
        (adMat X * adMat X) φ.2 k.2 else 0 := by
  rw [dN_entry, Ndot_coef]
  split_ifs <;> simp [Matrix.smul_apply, mul_assoc]

theorem abs_sub_midpt (e : Link ℤ) (k : Dir) : |(e.1 k : ℝ) - midpt e k| ≤ 1 / 2 := by
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> norm_num

theorem abs_midpt0 (d k : Dir) : |midpt ((0 : Pt ℤ), d) k| ≤ 1 / 2 := by
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply]
  split_ifs <;> norm_num

/-- The finite set of pairs `(cell slot, field label)` where `δ𝒢` can be nonzero. -/
def boxG (R : ℝ) : Finset ((Dir × LieIdx N) × FLab N) :=
  Finset.univ ×ˢ ((Lib.Misc.cubeI (⌈2 * R⌉ + 1) ×ˢ Finset.univ) ×ˢ Finset.univ)

/-- The finite set of pairs `(gauge slot, field label)` where `δ𝒩` can be nonzero. -/
def boxN (R : ℝ) : Finset (LieIdx N × FLab N) :=
  Finset.univ ×ˢ ((Lib.Misc.cubeI (⌈2 * R⌉ + 1) ×ˢ Finset.univ) ×ˢ Finset.univ)

theorem dG_supp (X : Lie N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R)
    (p : (Dir × LieIdx N) × FLab N) (hp : p ∉ boxG R) (m : Fin 3) : (dGk X χ R).labFF m p.2 (cellF p.1) = 0 := by
  rw [dG_entry]
  by_cases h : chiR χ R (midpt p.2.1 - midpt (cellF p.1).1) = 0
  · rw [h, zero_mul]
  · exfalso
    apply hp
    simp only [boxG, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    refine mem_boxP_of hχ hR p.2.1.1 _ (fun k => ?_) h
    have h1 := abs_sub_midpt p.2.1 k
    have h2 := abs_midpt0 p.1.1 k
    have e : (p.2.1.1 k : ℝ) = (midpt p.2.1 - midpt (cellF p.1).1) k + midpt ((0 : Pt ℤ), p.1.1) k +
      ((p.2.1.1 k : ℝ) - midpt p.2.1 k) := by simp only [Pi.sub_apply, cellF]; ring
    rw [e]
    calc _ ≤ |(midpt p.2.1 - midpt (cellF p.1).1) k + midpt ((0 : Pt ℤ), p.1.1) k| +
          |(p.2.1.1 k : ℝ) - midpt p.2.1 k| := abs_add_le _ _
      _ ≤ |(midpt p.2.1 - midpt (cellF p.1).1) k| + |midpt ((0 : Pt ℤ), p.1.1) k| +
          |(p.2.1.1 k : ℝ) - midpt p.2.1 k| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith

theorem dN_supp (X : Lie N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R)
    (p : LieIdx N × FLab N) (hp : p ∉ boxN R) (m : Fin 3) : (dNk X χ R).labGF m (0, p.1) p.2 = 0 := by
  rw [dN_entry]
  by_cases h : chiR χ R (ptR (0, p.1).1 - midpt p.2.1) = 0
  · rw [h, zero_mul]
  · exfalso
    apply hp
    simp only [boxN, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    refine mem_boxP_of hχ hR p.2.1.1 _ (fun k => ?_) h
    have h1 := abs_sub_midpt p.2.1 k
    have e : (p.2.1.1 k : ℝ) = -(ptR (0, p.1).1 - midpt p.2.1) k + ((p.2.1.1 k : ℝ) - midpt p.2.1 k) := by
      simp [ptR]
    rw [e]
    calc _ ≤ |-(ptR (0, p.1).1 - midpt p.2.1) k| + |(p.2.1.1 k : ℝ) - midpt p.2.1 k| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith

/-! ## Products with a vanishing factor -/

theorem coefProd_right_zero (f g : Fin 3 → ℝ) (hg : ∀ m, g m = 0) (n : ℕ) : coefProd ![f, g] n = 0 := by
  unfold coefProd
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs
  · rw [Fin.prod_univ_two]; simp [hg]
  · rfl

theorem coefProd_left_zero (f g : Fin 3 → ℝ) (hf : ∀ m, f m = 0) (n : ℕ) : coefProd ![f, g] n = 0 := by
  unfold coefProd
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs
  · rw [Fin.prod_univ_two]; simp [hf]
  · rfl

/-! ## The two traces at `t²` -/

section Traces

variable (W0 W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N) (G : TKer N (Link ℤ) (Link ℤ))
  (S : TKer N (Pt ℤ) (Pt ℤ))

/-- The equivalence of the pairs `(cell slot, field label)` given by a permutation of the axes. -/
def eG (π : Equiv.Perm Dir) : (Dir × LieIdx N) × FLab N ≃ (Dir × LieIdx N) × FLab N :=
  (π.prodCongr (Equiv.refl _)).prodCongr (lF π)

/-- The equivalence of the pairs `(gauge slot, field label)` given by a permutation of the axes. -/
def eN (π : Equiv.Perm Dir) : LieIdx N × FLab N ≃ LieIdx N × FLab N := (Equiv.refl _).prodCongr (lF π)

theorem T1_zero (hP : PGc X) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R)
    (hG : ∀ (π : Equiv.Perm Dir) e e', G 0 (lL π e) (lL π e') = G 0 e e')
    (hS : ∀ (π : Equiv.Perm Dir) x x', S 0 (Lib.Torus.permPt π x) (Lib.Torus.permPt π x') = S 0 x x') :
    ∑' p : (Dir × LieIdx N) × FLab N, coefProd ![fun m => (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutSigma G.labFF (M3.nOf X S).labGF
      ((oneLattice W0.toLocalTerms W1.toLocalTerms H X).cell p.1) p.2 m, fun m => (dGk X χ R).labFF m p.2 ((oneLattice W0.toLocalTerms W1.toLocalTerms H X).cell p.1)] ((2 : Fin 3) : ℕ) = 0 := by
  have hz : ∀ p : (Dir × LieIdx N) × FLab N, coefProd ![fun m => (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutSigma G.labFF (M3.nOf X S).labGF
      (cellF p.1) p.2 m, fun m => (dGk X χ R).labFF m p.2 (cellF p.1)] 2 =
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutSigma G.labFF (M3.nOf X S).labGF (cellF p.1) p.2 0 * (dGk X χ R).labFF 2 p.2 (cellF p.1) := by
    intro p
    have h0 : (dGk X χ R).labFF 0 p.2 (cellF p.1) = 0 := by rw [dG_coef X hP, if_neg (by decide)]
    have h1 : (dGk X χ R).labFF 1 p.2 (cellF p.1) = 0 := by rw [dG_coef X hP, if_neg (by decide)]
    rw [Lib.Series.coefProd_two]
    simp only [h0, h1, mul_zero, add_zero]
  refine (tsum_congr fun p => hz p).trans (tsum_avg _ _ (fun s => eG (perm6 s)) (fun s p => ?_) (fun p => ?_)
    (summable_of_ne_finset_zero (s := boxG R) fun p hp => by simp only [dG_supp X hχ hR p hp 2, mul_zero]))
  · exact cutSigma_perm W0 W1 H X G S hG hS (perm6 s) (cellF p.1) p.2
  · have h : ∀ s, (dGk X χ R).labFF 2 (eG (perm6 s) p).2 (cellF (eG (perm6 s) p).1) =
        (chiR χ R (midpt p.2.1 - midpt (cellF p.1).1) * (adMat X * adMat X) p.2.2 p.1.2) *
          Pq (perm6 s p.2.1.2) (perm6 s p.1.1) (fun k => (midpt p.2.1 - midpt (cellF p.1).1) ((perm6 s).symm k)) := by
      intro s
      show (dGk X χ R).labFF 2 (lF (perm6 s) p.2) (lF (perm6 s) (cellF p.1)) = _
      rw [dG_coef X hP, if_pos (show ((2 : Fin 3) : ℕ) = 2 from rfl)]
      simp only [lF_apply, midpt_lL]
      simp only [lL_apply]
      rw [show (fun k => midpt p.2.1 ((perm6 s).symm k)) - (fun k => midpt (cellF p.1).1 ((perm6 s).symm k)) =
        fun k => (midpt p.2.1 - midpt (cellF p.1).1) ((perm6 s).symm k) from rfl, chiR_perm]
      simp only [cellF]
      ring
    rw [Finset.sum_congr rfl fun s _ => h s, ← Finset.mul_sum, Pq_avg, mul_zero]

theorem T2_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R)
    (hG : ∀ (π : Equiv.Perm Dir) e e', G 0 (lL π e) (lL π e') = G 0 e e')
    (hS : ∀ (π : Equiv.Perm Dir) x x', S 0 (Lib.Torus.permPt π x) (Lib.Torus.permPt π x') = S 0 x x') :
    ∑' p : LieIdx N × FLab N, coefProd ![fun m => (dNk X χ R).labGF m ((oneLattice W0.toLocalTerms W1.toLocalTerms H X).gcell p.1) p.2,
      fun m => (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutY G.labFF (M3.nOf X S).labGF p.2 ((oneLattice W0.toLocalTerms W1.toLocalTerms H X).gcell p.1) m] ((2 : Fin 3) : ℕ) = 0 := by
  have hz : ∀ p : LieIdx N × FLab N, coefProd ![fun m => (dNk X χ R).labGF m (0, p.1) p.2,
      fun m => (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutY G.labFF (M3.nOf X S).labGF p.2 (0, p.1) m] 2 =
      (oneLattice W0.toLocalTerms W1.toLocalTerms H X).cutY G.labFF (M3.nOf X S).labGF p.2 (0, p.1) 0 * (dNk X χ R).labGF 2 (0, p.1) p.2 := by
    intro p
    have h0 : (dNk X χ R).labGF 0 (0, p.1) p.2 = 0 := by rw [dN_coef, if_neg (by decide)]
    have h1 : (dNk X χ R).labGF 1 (0, p.1) p.2 = 0 := by rw [dN_coef, if_neg (by decide)]
    rw [Lib.Series.coefProd_two]
    simp only [h0, h1, zero_mul, zero_add, mul_comm]
  refine (tsum_congr fun p => hz p).trans (tsum_avg _ _ (fun s => eN (perm6 s)) (fun s p => ?_) (fun p => ?_)
    (summable_of_ne_finset_zero (s := boxN R) fun p hp => by simp only [dN_supp X hχ hR p hp 2, mul_zero]))
  · exact cutY_perm W0 W1 H X G S hG hS (perm6 s) p.2 (0, p.1)
  · have h : ∀ s, (dNk X χ R).labGF 2 (0, (eN (perm6 s) p).1) (eN (perm6 s) p).2 =
        (chiR χ R (ptR 0 - midpt p.2.1) * ((2 * (p.2.1.1 p.2.1.2 : ℝ) + 1) / (192 * Real.pi ^ 2)) *
          (adMat X * adMat X) p.1 p.2.2) * sg (perm6 s p.2.1.2) := by
      intro s
      show (dNk X χ R).labGF 2 (0, p.1) (lF (perm6 s) p.2) = _
      rw [dN_coef, if_pos (show ((2 : Fin 3) : ℕ) = 2 from rfl)]
      simp only [lF_apply, midpt_lL]
      rw [qfrak_tgt]
      simp only [lL_apply]
      rw [show ptR 0 - (fun k => midpt p.2.1 ((perm6 s).symm k)) =
        fun k => (ptR 0 - midpt p.2.1) ((perm6 s).symm k) from rfl, chiR_perm]
      simp only [Lib.Torus.permPt, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      ring
    rw [Finset.sum_congr rfl fun s _ => h s, ← Finset.mul_sum, sg_avg, mul_zero]

/-- **l.planes on one lattice.** -/
theorem planes_core (hP : PGc X) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R)
    (hG : ∀ (π : Equiv.Perm Dir) e e', G 0 (lL π e) (lL π e') = G 0 e e')
    (hS : ∀ (π : Equiv.Perm Dir) x x', S 0 (Lib.Torus.permPt π x) (Lib.Torus.permPt π x') = S 0 x x') :
    FunctionalVarAbsConv (oneLattice W0.toLocalTerms W1.toLocalTerms H X) G.labFF (M3.nOf X S).labGF (dGk X χ R).labFF (dNk X χ R).labGF ∧
      functionalVar W0.toLocalTerms W1.toLocalTerms H X G (M3.nOf X S) (dGk X χ R) (dNk X χ R) 2 = 0 := by
  refine ⟨fun n => ⟨?_, ?_⟩, ?_⟩
  · refine summable_of_ne_finset_zero (s := boxG R) fun p hp => ?_
    exact (congrArg abs (coefProd_right_zero _ _ (fun m => dG_supp X hχ hR p hp m) n)).trans abs_zero
  · refine summable_of_ne_finset_zero (s := boxN R) fun p hp => ?_
    exact (congrArg abs (coefProd_left_zero _ _ (fun m => dN_supp X hχ hR p hp m) n)).trans abs_zero
  · unfold functionalVar LoopSpace.functionalVar
    rw [T1_zero W0 W1 H X G S hP hχ hR hG hS, T2_zero W0 W1 H X G S hχ hR hG hS]
    ring

end Traces

end YMFlow.M3.Proofs.Planes
