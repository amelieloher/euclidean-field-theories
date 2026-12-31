module

public import YMFlow.Paper.Defs.Coupling

/-!
# x.cubeproblem: where `∂F` lives (13:123, pointwise part)

"$F$ depends only on the four links of~$p$, which are internal to~$Y_R$" (13:123): the four links of the
plaquette `p` at the origin in the plane of `e_1`, `e_2` are internal links of `[-R,R]⁴` for `R ≥ 1` (on a
torus of side at least two); `F = ρ(U(p))` reads only these links; so the gradient `∂F` vanishes off them
and depends only on them.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The four links of `p` (in the order of the holonomy). -/
private def plaqLinks (L : ℕ+) : Set (Link (Torus L)) :=
  {((0 : Pt (Torus L)), (0 : Dir)), ((unit (0 : Dir) : Pt (Torus L)), (1 : Dir)),
    ((unit (1 : Dir) : Pt (Torus L)), (0 : Dir)), ((0 : Pt (Torus L)), (1 : Dir))}

/-- `F = ρ(U(p))` reads only the four links of `p`. -/
private theorem plaqRho_congr {V V' : Field (Torus L) (SU N)} (h : ∀ f ∈ plaqLinks L, V f = V' f) :
    plaqRho V = plaqRho V' := by
  unfold plaqRho hol plaq0 plane12
  simp only [zero_add]
  rw [h _ (by simp [plaqLinks]), h _ (by simp [plaqLinks]), h _ (by simp [plaqLinks]),
    h _ (by simp [plaqLinks])]

/-- A point whose coordinates are `0` or `1` lies in `[-R,R]⁴`, `R ≥ 1`, on a torus of side `≥ 2`. -/
private theorem mem_cube_of_01 (hL : 2 ≤ (L : ℕ)) {R : ℕ} (hR : 1 ≤ R) (x : Pt (Torus L))
    (hx : ∀ i, x i = 0 ∨ x i = 1) : x ∈ centredCubeT (L := L) R := by
  intro i
  rcases hx i with h | h
  · rw [h]
    show (ZMod.valMinAbs (0 : ZMod (L : ℕ))).natAbs ≤ R
    rw [ZMod.valMinAbs_zero]
    omega
  · rw [h]
    show (ZMod.valMinAbs (1 : ZMod (L : ℕ))).natAbs ≤ R
    have h1 : ((1 : ℕ) : ZMod (L : ℕ)).valMinAbs = 1 :=
      ZMod.valMinAbs_natCast_of_le_half (by omega)
    rw [Nat.cast_one] at h1
    rw [h1]
    simpa using hR

private theorem unit_01 (j i : Dir) : (unit j : Pt (Torus L)) i = 0 ∨ (unit j : Pt (Torus L)) i = 1 := by
  unfold unit
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The four links of `p` are internal links of `[-R,R]⁴`. -/
private theorem plaqLinks_subset (hL : 2 ≤ (L : ℕ)) {R : ℕ} (hR : 1 ≤ R) :
    plaqLinks L ⊆ internalLinks (centredCubeT (L := L) R) := by
  have h0 : (0 : Pt (Torus L)) ∈ centredCubeT (L := L) R :=
    mem_cube_of_01 hL hR _ fun _ => Or.inl rfl
  have hu : ∀ j : Dir, (unit j : Pt (Torus L)) ∈ centredCubeT (L := L) R :=
    fun j => mem_cube_of_01 hL hR _ (unit_01 j)
  have h01 : (unit (0 : Dir) + unit (1 : Dir) : Pt (Torus L)) ∈ centredCubeT (L := L) R := by
    refine mem_cube_of_01 hL hR _ fun i => ?_
    fin_cases i <;> simp [unit]
  intro e he
  simp only [plaqLinks, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨h0, by simpa [Link.tgt] using hu 0⟩
  · exact ⟨hu 0, h01⟩
  · exact ⟨hu 1, by simpa [Link.tgt, add_comm] using h01⟩
  · exact ⟨h0, by simpa [Link.tgt] using hu 1⟩

/-- `∂F` vanishes off the internal links of `[-R,R]⁴` and depends only on them (13:123). -/
theorem gradField_plaqRho_support (hL : 2 ≤ (L : ℕ)) {R : ℕ} (hR : 1 ≤ R) :
    (∀ (U : Field (Torus L) (SU N)) e, e ∉ internalLinks (centredCubeT (L := L) R) →
      gradField plaqRho U e = 0) ∧
    DependsOn (gradField (plaqRho : Field (Torus L) (SU N) → ℝ))
      (internalLinks (centredCubeT (L := L) R)) := by
  have hsub := plaqLinks_subset hL hR
  refine ⟨fun U e he => ?_, fun U U' h => ?_⟩
  · have hc : (fun X : Lie N => plaqRho (expMul (atLink e X) U)) =
        fun _ => plaqRho (expMul (0 : Field (Torus L) (Lie N)) U) := by
      funext X
      refine plaqRho_congr fun f hf => ?_
      have hfe : f ≠ e := fun hfe => he (hfe ▸ hsub hf)
      simp [expMul, atLink, hfe]
    unfold gradField lieGrad
    rw [hc, fderiv_fun_const]
    simp
  · funext e
    unfold gradField lieGrad
    have hc : (fun X : Lie N => plaqRho (expMul (atLink e X) U)) =
        fun X => plaqRho (expMul (atLink e X) U') := by
      funext X
      refine plaqRho_congr fun f hf => ?_
      simp [expMul, h f (hsub hf)]
    rw [hc]

end YMFlow.M456.Proofs.CubeProblem
