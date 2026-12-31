module

public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Obs.Classes.PolyTerms
public import SigmaModel.Proofs.Drift.FiniteSide.PolyGram

/-! Affine tests of the nominal polynomials, L2119 and L2128–L2131. -/

public section

namespace SigmaModel.RestoreBoundsAux

open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem identity_mem (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) :
    (false, false, false) ∈ R.sym := by
  rcases hs with h | h <;> rw [h] <;> simp [turnCodes]

private theorem graph_displacements {h : ℕ} (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (Y : Lattice) (E : Finset (EdgeOf Lattice))
    (d : Fin h → Site 0 0 × Site 0 0) (hd : R.graph Y d = E) (i : Fin h) :
    (d i).1 ∈ (Periods.plane.sites E).image (fun x => toPlane (x - Y)) ∧
      (d i).2 ∈ (Periods.plane.sites E).image (fun x => toPlane (x - Y)) := by
  have he := LocScore.polyOffsets_mem R.sym d (toPlane Y) (identity_mem R hs) i
  have h1 := LocScore.polyGraphSites_map _ _ he.1
  have h2 := LocScore.polyGraphSites_map _ _ he.2
  change _ ∈ Periods.plane.sites (R.graph Y d) at h1 h2
  rw [hd] at h1 h2
  refine ⟨Finset.mem_image.mpr ⟨_, h1, ?_⟩, Finset.mem_image.mpr ⟨_, h2, ?_⟩⟩ <;>
    simp only [sqMap, Bool.false_eq_true, ite_false, toLattice_add, toLattice_toPlane,
      add_sub_cancel_left] <;> cases d i <;> rfl

private theorem finite_graph_displacements {h : ℕ}
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (Y : Lattice) (E : Finset (EdgeOf Lattice)) :
    ∃ S : Finset (Fin h → Site 0 0 × Site 0 0), ∀ d, R.graph Y d = E → d ∈ S := by
  let U := (Periods.plane.sites E).image (fun x => toPlane (x - Y))
  let S : Finset (Fin h → Site 0 0 × Site 0 0) :=
    Finset.univ.image (fun f : Fin h → U × U => fun i => ((f i).1.val, (f i).2.val))
  refine ⟨S, fun d hd => Finset.mem_image.mpr ?_⟩
  have hm := graph_displacements R hs Y E d hd
  exact ⟨fun i => (⟨(d i).1, (hm i).1⟩, ⟨(d i).2, (hm i).2⟩),
    Finset.mem_univ _, by funext i; exact Prod.ext rfl rfl⟩

private theorem affine_poly_test {h : ℕ} (hh : 1 ≤ h)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (d : Fin h → Site 0 0 × Site 0 0) (Y : Lattice) (μ : Fin 2) :
    let f := fun t : ℝ => polyTermOn R.sym d (toPlane Y)
      (Periods.plane.extend (fun x => tilt R.frame (t * (x μ - Y μ : ℤ))))
    f 0 = 0 ∧ iteratedDeriv 2 f 0 = 0 := by
  let o := toPlane Y
  let q (μ : Fin 2) (t : ℝ) (x : Site 0 0) :=
    tilt R.frame (t * (toLattice x μ - Y μ : ℤ))
  change polyTermOn R.sym d o (q μ 0) = 0 ∧
    iteratedDeriv 2 (fun t => polyTermOn R.sym d o (q μ t)) 0 = 0
  fin_cases μ
  · have ht := (PolyTerms.proof n h R.sym d o hh hs).2.2.2.2.1 R.e R.v R.frame
    exact ⟨ht.1, ht.2.1⟩
  · let γ : Bool × Bool × Bool := (true, false, true)
    have hγ : γ ∈ R.sym := by rcases hs with h | h <;> rw [h] <;> simp [γ, turnCodes]
    have hcov := (PolyTerms.proof n h R.sym d o hh hs).2.2.2.1 γ hγ
    let w (t : ℝ) (x : Site 0 0) :=
      tilt R.frame (t * (coordInt x.1 - coordInt (sqMap γ o).1 : ℤ))
    have he (t : ℝ) : polyTermOn R.sym d o (q 1 t) =
        polyTermOn R.sym d (sqMap γ o) (w t) := by
      rw [hcov]
      rfl
    have ht := (PolyTerms.proof n h R.sym d (sqMap γ o) hh hs).2.2.2.2.1 R.e R.v R.frame
    change polyTermOn R.sym d o (q 1 0) = 0 ∧
      iteratedDeriv 2 (fun t => polyTermOn R.sym d o (q 1 t)) 0 = 0
    simp_rw [he]
    exact ⟨ht.1, ht.2.1⟩

private theorem affine_poly_smooth {h : ℕ} (d : Fin h → Site 0 0 × Site 0 0)
    (Y : Lattice) (μ : Fin 2) :
    ContDiffAt ℝ 2 (fun t : ℝ => polyTermOn R.sym d (toPlane Y)
      (Periods.plane.extend (fun x => tilt R.frame (t * (x μ - Y μ : ℤ))))) 0 := by
  change ContDiffAt ℝ 2 (fun t : ℝ => polyTermOn R.sym d (toPlane Y)
    (fun x => tilt R.frame (t * (toLattice x μ - Y μ : ℤ)))) 0
  simp_rw [DriftFiniteSide.shapeGram_eq_tilt, DriftFiniteSide.shapeGram]
  apply ContDiffAt.sub
  · apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro g hg
    apply contDiffAt_prod
    intro i hi
    exact (Real.contDiff_sin.contDiffAt.comp 0
      ((contDiffAt_id.mul contDiffAt_const).sub (contDiffAt_id.mul contDiffAt_const))).mul
      (Real.contDiff_sin.contDiffAt.comp 0
      ((contDiffAt_id.mul contDiffAt_const).sub (contDiffAt_id.mul contDiffAt_const)))
  · apply ContDiffAt.mul contDiffAt_const
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro i hi
    apply ContDiffAt.add <;> exact
      (Real.contDiff_sin.contDiffAt.comp 0
        ((contDiffAt_id.mul contDiffAt_const).sub (contDiffAt_id.mul contDiffAt_const))).mul
      (Real.contDiff_sin.contDiffAt.comp 0
        ((contDiffAt_id.mul contDiffAt_const).sub (contDiffAt_id.mul contDiffAt_const)))

/-- The tested polynomial terms have zero aligned value and both affine coefficients. -/
theorem polyRaw_tests (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (B : 𝕜) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (μ : Fin 2) :
    R.testValue (R.polyRaw B Y P E) = 0 ∧ R.testSlope μ Y (R.polyRaw B Y P E) = 0 := by
  let q (t : ℝ) := fun x : Lattice => tilt R.frame (t * (x μ - Y μ : ℤ))
  have hq : q 0 = fun _ => tilt R.frame 0 := by funext x; simp [q]
  let f (p : ℕ × ℕ) (t : ℝ) : ℝ :=
    ∑' d : Fin p.2 → Site 0 0 × Site 0 0,
      if Periods.plane.sites E = P ∧ R.graph Y d = E then
        R.poly p.1 p.2 d * polyTermOn R.sym d (toPlane Y) (Periods.plane.extend (q t)) else 0
  have ht (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      ContDiffAt ℝ 2 (f p) 0 ∧ f p 0 = 0 ∧ iteratedDeriv 2 (f p) 0 = 0 := by
    have hh : 1 ≤ p.2 := by simp [polyOrders] at hp; rcases hp with h|h|h|h|h <;> simp [h]
    obtain ⟨S, hS⟩ := finite_graph_displacements (h := p.2) R hs Y E
    let g (d : Fin p.2 → Site 0 0 × Site 0 0) (t : ℝ) :=
      if Periods.plane.sites E = P ∧ R.graph Y d = E then
        R.poly p.1 p.2 d * polyTermOn R.sym d (toPlane Y) (Periods.plane.extend (q t)) else 0
    have he : f p = ∑ d ∈ S, g d := by
      funext t
      rw [Finset.sum_apply]
      exact tsum_eq_sum fun d hd => ite_eq_right fun h => hd (hS d h.2)
    have hg (d : Fin p.2 → Site 0 0 × Site 0 0) :
        ContDiffAt ℝ 2 (g d) 0 ∧ g d 0 = 0 ∧ iteratedDeriv 2 (g d) 0 = 0 := by
      by_cases hd : Periods.plane.sites E = P ∧ R.graph Y d = E
      · simp only [g, ite_eq_left hd]
        have hsm := affine_poly_smooth R d Y μ
        have htest := affine_poly_test R hh hs d Y μ
        refine ⟨contDiffAt_const.mul hsm, ?_, ?_⟩
        · have h0 : polyTermOn R.sym d (toPlane Y) (Periods.plane.extend (q 0)) = 0 :=
            htest.1
          rw [h0, mul_zero]
        · rw [iteratedDeriv_const_mul _ hsm, htest.2, mul_zero]
      · simp only [g, ite_eq_right hd]
        exact ⟨contDiffAt_const, trivial, by simp⟩
    rw [he]
    refine ⟨?_, ?_, ?_⟩
    · have heq : (∑ d ∈ S, g d) = fun t => ∑ d ∈ S, g d t := by
        funext t
        rw [Finset.sum_apply]
      rw [heq]
      exact ContDiffAt.sum fun d _ => (hg d).1
    · simp [Finset.sum_apply, fun d => (hg d).2.1]
    · rw [iteratedDeriv_sum (fun d _ => (hg d).1)]
      simp [fun d => (hg d).2.2]
  let g (p : ℕ × ℕ) (t : ℝ) := B ^ ((p.2 : ℤ) - p.1) * (f p t : 𝕜)
  have hg (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      ContDiffAt ℝ 2 (g p) 0 ∧ g p 0 = 0 ∧ iteratedDeriv 2 (g p) 0 = 0 := by
    obtain ⟨hsm, h0, h2⟩ := ht p hp
    let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
    have hcast := L.contDiff.contDiffAt.comp 0 hsm
    refine ⟨contDiffAt_const.mul hcast, by simp [g, h0], ?_⟩
    change iteratedDeriv 2 (fun t => B ^ ((p.2 : ℤ) - p.1) * (L ∘ f p) t) 0 = 0
    rw [iteratedDeriv_const_mul _ hcast, iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_left hsm le_rfl]
    change B ^ ((p.2 : ℤ) - p.1) * L (iteratedFDeriv ℝ 2 (f p) 0 (fun _ => 1)) = 0
    rw [← iteratedDeriv_eq_iteratedFDeriv, h2, map_zero, mul_zero]
  have he : (fun t => R.polyRaw B Y P E (q t)) = ∑ p ∈ polyOrders, g p := by
    funext t
    rw [Finset.sum_apply]
    rfl
  refine ⟨?_, ?_⟩
  · unfold Restoration.testValue
    rw [← hq, show R.polyRaw B Y P E (q 0) = (∑ p ∈ polyOrders, g p) 0 from congrFun he 0]
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun p hp => (hg p hp).2.1
  · unfold Restoration.testSlope
    change iteratedDeriv 2 (fun t => R.polyRaw B Y P E (q t)) 0 = 0
    rw [he, iteratedDeriv_sum (fun p hp => (hg p hp).1)]
    exact Finset.sum_eq_zero fun p hp => (hg p hp).2.2

end SigmaModel.RestoreBoundsAux
