module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Ward.RV9
public import YMFlow.Lib.Graphs.RAA4

/-!
# l.ends, helper: the vertices of the joint space at the fine labels (B:603-614)

At fine labels only the fine field varies and the coarse field stays at `U^{(t)}`: the vertices of `Φ` are those of the fine lattice at the fixed
coarse field (`finePhiVert_eq`), the derivatives of `𝒟` and the vertices of `𝒲` are those of the fine lattice (`jointDker_inl`, `jointWVert_inl`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open scoped Topology
open Filter YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The joint label of a coarse label. -/
@[expose] def cl (p : FLab N) : JLab N := (.inr p.1, p.2)

private theorem jFine_slice {l : ℕ} (is : Fin l → FLab N) (s : Fin l → ℝ) :
    jFine (∑ r, s r • (Pi.single (Lib.Graphs.jl (is r)).1 (lieBasis N (Lib.Graphs.jl (is r)).2) : JLink → Lie N)) =
      0 + ∑ r, s r • atLink (is r).1 (lieBasis N (is r).2) := by
  funext e
  simp only [jFine, Lib.Graphs.jl, zero_add, Finset.sum_apply, Pi.smul_apply, atLink]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : e = (is r).1
  · subst h; simp
  · rw [Pi.single_eq_of_ne (by simpa using h)]; simp [h]

private theorem jCoarse_slice {l : ℕ} (is : Fin l → FLab N) (s : Fin l → ℝ) :
    jCoarse (∑ r, s r • (Pi.single (Lib.Graphs.jl (is r)).1 (lieBasis N (Lib.Graphs.jl (is r)).2) : JLink → Lie N)) = 0 := by
  funext e
  simp only [jCoarse, Lib.Graphs.jl, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun r _ => by rw [Pi.single_eq_of_ne (by simp), smul_zero]

/-- The derivative at fine labels of a function of the two parts of the joint field. -/
theorem labDeriv_inl (F : Field ℤ (Lie N) → Field ℤ (Lie N) → ℝ) {l : ℕ} (is : Fin l → FLab N) :
    labDeriv (fun A : JLink → Lie N => F (jFine A) (jCoarse A)) (fun r => Lib.Graphs.jl (is r)) =
      dirDeriv (fun A => F A 0) 0 (fun r => (is r).1) fun r => lieBasis N (is r).2 := by
  unfold labDeriv dirDeriv
  simp only [jFine_slice, jCoarse_slice]

variable {ε c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (X : Lie N)

/-- **The vertices of `Φ` at fine labels** are those of the fine lattice at the fixed coarse field. -/
theorem finePhiVert_eq {l : ℕ} (is : Fin l → FLab N) (n : Fin 3) :
    finePhiVert K W0 X is n = jointPhiVert K W0 X (fun r => Lib.Graphs.jl (is r)) n := by
  unfold finePhiVert jointPhiVert
  refine congrArg _ (funext fun t => ?_)
  rw [labDeriv_inl (fun A B => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t) (transField (fineX K.b X) t A)
    (transField X t B)) is]
  simp only [transField_zero]
  rfl

/-- **The derivatives of `𝒟` at fine labels.** -/
theorem jointDker_inl (b : ℕ) {l : ℕ} (is : Fin l → FLab N) (n : Fin 3) (e : Link ℤ) (x : Pt ℤ) :
    jointDker b X (fun r => Lib.Graphs.jl (is r)) n (.inl e) x = Dker (fineX b X) is n e x := by
  funext α β
  unfold jointDker Dker
  refine congrArg _ (funext fun t => ?_)
  exact labDeriv_inl (fun A _ => inner ℝ (lieBasis N α) (transDA (fineX b X) t A (Pi.single x (lieBasis N β)) e)) is

private theorem allL_fl {l : ℕ} (is : Fin l → FLab N) : AllL (List.ofFn fun r => Lib.Graphs.jl (is r)) := fun i hi => by
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hi
  rfl

/-- **The vertices of `𝒲` at fine labels.** -/
theorem jointWVert_inl (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {m : ℕ} (is : Fin (m + 1) → FLab N) :
    jointWVert K W1 H X (fun r => Lib.Graphs.jl (is r)) = calWVert W1.toLocalTerms H (fineX K.b X) is := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hF := frg_haar_fine H X hb
  have hC := frg_haar_coarse H X hb
  have hs := jointWVert_split (H := H) (X := X) K W1 fun r => Lib.Graphs.jl (is r)
  set l := List.ofFn fun r => Lib.Graphs.jl (is r) with hl
  have hne : l ≠ [] := by rw [hl, ne_eq, List.ofFn_eq_nil_iff]; omega
  have hmem : Lib.Graphs.jl (is 0) ∈ l := (List.mem_ofFn' _ _).2 ⟨0, rfl⟩
  have c1 := emb_cd W1.toLocalTerms (fineX K.b X) fun r => Lib.Graphs.jl (is r)
  have c2 : ContDiffAt ℝ 2 (PhG (fun e t (A : JLink → Lie N) => hL H (fineX K.b X) e t (A (.inl e))) l) 0 := by
    rw [hl, List.ofFn_succ]; exact hF.cd _ _
  have c3 : tT (PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) l) = 0 := by
    have e : PhG (fun e t (A : JLink → Lie N) => hL H X e t (A (.inr e))) l =ᶠ[𝓝 0] fun _ => 0 := hC.ev_lt.mono fun t ht => by
      unfold PhG
      exact (tsum_congr fun p => hC.dD_off_term p ht l hmem (by simp [Lib.Graphs.jl])).trans tsum_zero
    rw [tT_congr e, tT_const]; simp
  rw [c3, add_zero, ← tT_add c1 c2] at hs
  funext n
  refine (congrArg (fun a : T3 => a n) hs).trans ?_
  refine congrArg (fun a : T3 => a n) (tT_congr (hF.ev_lt.mono fun t ht => ?_) : _ = tT fun t =>
    transDerivW W1.toLocalTerms (fineX K.b X) t (fun m => (is m).1) (fun m => lieBasis N (is m).2) +
      dirDeriv (negLogHaar H (fineX K.b X) t) 0 (fun m => (is m).1) fun m => lieBasis N (is m).2)
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← PhL_ofFn, emb, if_pos (allL_fl is), List.map_ofFn]
    rfl
  · rw [← (hF.dD_total ht l).2 hne, hl, ← labDeriv_eq]
    exact labDeriv_inl (fun A _ => negLogHaar H (fineX K.b X) t A) is

end YMFlow.M3.Proofs.Ends
