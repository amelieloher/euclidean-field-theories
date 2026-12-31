module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Step.FoldTerm.Projection
public import SigmaModel.Proofs.Spin.Rough.Lift
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! # FoldTermBound (L1885–L1893, L2114)
The plane rotation budget dominates that of each periodic pullback. Summation over
the fibers of the key projection preserves the weighted mass.
-/

public section

namespace SigmaModel.FoldTerm

open scoped Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  (T : Periods G)

private abbrev Key (G : Type) := Finset G × Finset (EdgeOf G)

private abbrev Fiber (P : Finset G) (E : Finset (EdgeOf G)) :=
  {p : Key Lattice // p.1.image T.proj = P ∧ p.2.image T.projEdge = E}

private noncomputable def keyProj (p : Key Lattice) : Key G :=
  (p.1.image T.proj, p.2.image T.projEdge)

private noncomputable def term (F : TermFamily 𝕜 n Lattice) (Y : G)
    (p : Key Lattice) (q : Config G n) : 𝕜 :=
  F (T.lift Y) p.1 p.2 (fun x => q (T.proj x))

private theorem fold_local {F : TermFamily 𝕜 n Lattice} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular Periods.plane r M u s δ) (Y : G)
    (P : Finset G) (E : Finset (EdgeOf G)) (p : Fiber T P E) :
    DependsOn (term T F Y p.val) (T.sites E : Set G) := by
  intro q q' hq
  apply hF.isLocal
  intro x hx
  apply hq
  change T.proj x ∈ T.sites E
  rw [← p.property.2, T.sites_projEdge]
  exact Finset.mem_image_of_mem T.proj hx

private theorem fold_smoothJet {F : TermFamily 𝕜 n Lattice} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular Periods.plane r M u s δ) (hu : 0 ≤ u)
    {N : Lattice → Finset Lattice → Finset (EdgeOf Lattice) → ℝ}
    (hN : ∀ o P E, Periods.plane.JetLe r u o E (F o P E) (N o P E))
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (p : Fiber T P E) :
    T.SmoothLe r u Y E (term T F Y p.val) (N (T.lift Y) p.val.1 p.val.2) := by
  have he := p.property.2
  refine ⟨?_, ?_⟩
  · intro q hq m A
    exact hF.smooth _ _ _ (fun x => q (T.proj x)) (fun e hem => by
      rw [T.diff_pullback]
      apply hq
      rw [← he]
      exact Finset.mem_image_of_mem _ hem) m (fun j x => A j (T.proj x))
  · change T.JetLe r u Y E (fun q => F (T.lift Y) p.val.1 p.val.2
      (fun x => q (T.proj x))) _
    simpa only [T.proj_lift, he] using T.jetLe_pullback hu (hN (T.lift Y) p.val.1 p.val.2)

private theorem fold_support {F : TermFamily 𝕜 n Lattice} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular Periods.plane r M u s δ) (Y : G)
    (P : Finset G) (E : Finset (EdgeOf G)) (h : T.foldTerms F Y P E ≠ 0) :
    Y ∈ T.sites E ∧ T.sites E ⊆ P ∧ T.Connected P := by
  by_contra hbad
  have hzero (p : Fiber T P E) : F (T.lift Y) p.val.1 p.val.2 = 0 := by
    by_contra hn
    obtain ⟨ho, hs, hc⟩ := hF.supp _ _ _ hn
    apply hbad
    have he := T.sites_projEdge p.val.2
    rw [p.property.2] at he
    refine ⟨?_, ?_, ?_⟩
    · rw [he, ← T.proj_lift Y]
      exact Finset.mem_image_of_mem _ ho
    · rw [he]
      simpa only [p.property.1] using Finset.image_subset_image (f := T.proj) hs
    · rw [← p.property.1]
      exact T.connected_image hc
  apply h
  funext q
  change (∑' p : Fiber T P E, term T F Y p.val q) = 0
  have hz (p : Fiber T P E) : term T F Y p.val q = 0 := by
    simp [term, hzero p]
  simp only [hz, tsum_zero]

private theorem budget_nonneg [Nonempty (Sph n)] {F : TermFamily 𝕜 n Lattice}
    {r : ℕ} {u : ℝ} (hu : 0 < u)
    {N : Lattice → Finset Lattice → Finset (EdgeOf Lattice) → ℝ}
    (hN : ∀ o P E, Periods.plane.JetLe r u o E (F o P E) (N o P E)) :
    ∀ o P E, 0 ≤ N o P E := by
  let q : Config Lattice n := fun _ => Classical.choice inferInstance
  intro o P E
  exact (norm_nonneg _).trans (LogSmooth.jet_value (hN o P E) hu q (by
    intro e he
    simp only [Periods.diff, q, sub_self, norm_zero]
    positivity))

private theorem folded_budget {M : ℕ} {s δ : ℝ} (hM : 0 < M) (hs : 0 ≤ s)
    (b : Key Lattice → ℝ) (hb0 : ∀ p, 0 ≤ b p)
    (hbound : ∀ S : Finset (Key Lattice),
      ∑ p ∈ S, Real.exp (s * Periods.plane.load M p.1) * b p ≤ δ) :
    Summable b ∧ ∀ S : Finset (Key G),
      ∑ p ∈ S, Real.exp (s * T.load M p.1) *
        (∑' z : Fiber T p.1 p.2, b z.val) ≤ δ := by
  let w (p : Key Lattice) := Real.exp (s * Periods.plane.load M p.1)
  let w' (p : Key G) := Real.exp (s * T.load M p.1)
  have hwb0 (p : Key Lattice) : 0 ≤ w p * b p :=
    mul_nonneg (Real.exp_pos _).le (hb0 p)
  have hwb : Summable (fun p => w p * b p) := summable_of_sum_le hwb0 hbound
  have hb : Summable b := hwb.of_nonneg_of_le hb0 fun p =>
    le_mul_of_one_le_left (hb0 p) (Real.one_le_exp (by
      exact mul_nonneg hs (Nat.cast_nonneg _)))
  refine ⟨hb, ?_⟩
  let f (p : Key G) := ∑' z : (keyProj T) ⁻¹' {p}, w z.val * b z.val
  have hf : HasSum f (∑' p, w p * b p) := hwb.hasSum.tsum_fiberwise (keyProj T)
  have hle (p : Key G) :
      w' p * (∑' z : Fiber T p.1 p.2, b z.val) ≤ f p := by
    let e : Fiber T p.1 p.2 ≃ (keyProj T) ⁻¹' {p} :=
      Equiv.subtypeEquivRight fun z => by
        simp [keyProj, Prod.ext_iff]
    have hbf : Summable (fun z : Fiber T p.1 p.2 => b z.val) := hb.subtype _
    have hwf : Summable (fun z : Fiber T p.1 p.2 => w z.val * b z.val) := hwb.subtype _
    calc
      _ = ∑' z : Fiber T p.1 p.2, w' p * b z.val := tsum_mul_left.symm
      _ ≤ ∑' z : Fiber T p.1 p.2, w z.val * b z.val :=
        (hbf.mul_left _).tsum_le_tsum (fun z => by
          apply mul_le_mul_of_nonneg_right _ (hb0 _)
          apply Real.exp_le_exp.mpr
          have hz := SpinRough.load_proj_le T hM z.val.1
          rw [z.property.1] at hz
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz) hs) hwf
      _ = f p := e.tsum_eq (fun z => w z.val * b z.val)
  intro S
  calc
    _ ≤ ∑ p ∈ S, f p := Finset.sum_le_sum fun p _ => hle p
    _ ≤ ∑' p, f p := hf.summable.sum_le_tsum _ fun p _ => tsum_nonneg fun z => hwb0 z.val
    _ = ∑' p, w p * b p := hf.tsum_eq
    _ ≤ δ := Real.tsum_le_of_sum_le hwb0 hbound

end SigmaModel.FoldTerm

namespace SigmaModel

open FoldTerm

theorem FoldTermBound.proof : FoldTermBound.Stmt := by
  classical
  intro 𝕜 _ n _ G _ T r M u s δ F hu hs hF
  obtain ⟨N, hN, hbound⟩ := hF.bound
  have hN0 := budget_nonneg hu hN
  have hb (Y : G) := folded_budget T hF.scale_pos hs
    (fun p => N (T.lift Y) p.1 p.2) (fun p => hN0 _ _ _) (hbound (T.lift Y))
  let B (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) :=
    ∑' p : Fiber T P E, N (T.lift Y) p.val.1 p.val.2
  have hsum (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) :
      Summable (fun p : Fiber T P E => N (T.lift Y) p.val.1 p.val.2) :=
    (hb Y).1.subtype _
  have hj (Y : G) (P : Finset G) (E : Finset (EdgeOf G)) (p : Fiber T P E) :=
    fold_smoothJet T hF hu.le hN Y P E p
  refine ⟨⟨hF.scale_pos, fold_support T hF, ?_, ?_, ?_, ⟨B, ?_, ?_⟩⟩, ?_⟩
  · intro Y P E q q' hq
    exact tsum_congr fun p => fold_local T hF Y P E p hq
  · intro Y P E g q
    exact tsum_congr fun p => hF.invariant (T.lift Y) p.val.1 p.val.2 g
      (fun x => q (T.proj x))
  · intro Y P E q hq m A
    exact Tools.jetLe_tsum_smooth hu (hsum Y P E) (fold_local T hF Y P E)
      (fun p => (hj Y P E p).1) (fun p => (hj Y P E p).2) q hq m A
  · intro Y P E
    exact Tools.jetLe_tsum hu (hsum Y P E) (fold_local T hF Y P E)
      (fun p => (hj Y P E p).1) (fun p => (hj Y P E p).2)
  · intro Y S
    exact (hb Y).2 S
  · intro Y P E V hV
    refine (hsum Y P E).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    exact Tools.jetLe_value (hj Y P E p).2 hu V hV

end SigmaModel
