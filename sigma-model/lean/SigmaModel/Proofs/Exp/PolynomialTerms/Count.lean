module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Geometry
public import SigmaModel.Proofs.Exp.PolynomialTerms.Coefficients

/-! Counting possible origins of a polynomial whose support meets a site (L1646). -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] noncomputable def origins {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (l : G' × Finset G') : Finset G :=
  (X.sites {l.1}).filter fun x => key X r x = l

theorem origins_disjoint {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    {l l' : G' × Finset G'} (hne : l ≠ l') :
    Disjoint (origins X r l) (origins X r l') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2)

private noncomputable def graphBall (y : G') (R : ℕ) : Finset G' :=
  (Finset.Icc (fun _ : Fin 2 => -(R : ℤ)) (fun _ => (R : ℤ))).image
    (fun z => y + X.T'.proj z)

private theorem mem_graphBall {y o : G'} {R : ℕ} (hd : X.T'.graphDist y o ≤ R) :
    o ∈ graphBall X y R := by
  obtain ⟨z,hz,hn⟩ := ObsLoads.graphDist_witness X.T' y o
  refine Finset.mem_image.mpr ⟨z, ?_, by rw [hz]; abel⟩
  rw [Finset.mem_Icc]
  have hb (i : Fin 2) : (z i).natAbs ≤ R := by
    have h := hn.trans_le hd
    unfold stepNorm at h
    have h' : i = 0 ∨ i = 1 := by omega
    rcases h' with rfl | rfl <;> omega
  have hh (i : Fin 2) : |z i| ≤ (R : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hb i
  exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩

private theorem graphBall_card (y : G') (R : ℕ) :
    (graphBall X y R).card ≤ (2*R+1)^2 :=
  Finset.card_image_le.trans (ObsLoads.card_lattice_box R).le

theorem origin_count (hg : X.g.IsLawful) {L : ℕ} (hside : X.g.side ≤ 5*L)
    (hM' : 1 ≤ X.M') (hM : X.M' ≤ X.M) (hbig : (X.M : ℝ) ≤ X.big)
    {C : ℝ} (hC : 0 < C)
    (hload : ∀ {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G),
      (X.T'.load X.M' (polySupport X r x) : ℝ) ≤ C*(1+(polyRadius r : ℝ)/X.M'))
    {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (j : Fin 2)
    (y : G') (Y : Finset (G' × Finset G'))
    (hy : ∀ l ∈ Y, y ∈ X.supp (.term (.poly j) l.1 l.2 0)) :
    ((Y.biUnion (origins X r)).card : ℝ) ≤
      ((20*L+1 : ℝ)^2 * (6*C+3)^2) * X.big^2 * (1+(polyRadius r : ℝ))^2 := by
  let R := ⌈3*C*((X.M' : ℝ)+polyRadius r)⌉₊
  have hsub : Y.biUnion (origins X r) ⊆ X.sites (graphBall X y R) := by
    intro x hx
    obtain ⟨l,hl,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx,hkey⟩ := Finset.mem_filter.mp hx
    have hys := hy l hl
    rw [← hkey, key_supp] at hys
    have hd := origin_distance X hC hload hM' r x hys
    have hd' : X.T'.graphDist y l.1 ≤ R := by
      rw [← hkey]
      exact Nat.cast_le.mp (hd.trans (Nat.le_ceil _))
    obtain ⟨o,ho,hx'⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_singleton] at ho
    subst o
    exact Finset.mem_biUnion.mpr ⟨l.1,mem_graphBall X hd',hx'⟩
  have hc : X.g.block.card ≤ (20*L+1)^2 := by
    have hb := ObsEnergy.block_card_le hg
    rw [Fintype.card_coe] at hb
    unfold ObsEnergy.blockBox at hb
    have he : (Finset.Icc (fun _ : Fin 2 => -(2*(X.g.side : ℤ)))
        (fun _ => 2*(X.g.side : ℤ))).card = (2*(2*X.g.side)+1)^2 := by
      exact_mod_cast ObsLoads.card_lattice_box (2*X.g.side)
    rw [he] at hb
    exact hb.trans (Nat.pow_le_pow_left (by omega) 2)
  have hcard : (Y.biUnion (origins X r)).card ≤ (2*R+1)^2 * (20*L+1)^2 := by
    refine (Finset.card_le_card hsub).trans ?_
    unfold StepOn.sites sitesOf
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun o _ =>
      Finset.card_image_le.trans hc)).trans (Nat.mul_le_mul_right _ (graphBall_card X y R))
  have hR : (R : ℝ) ≤ 3*C*((X.M' : ℝ)+polyRadius r)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hm' : (1 : ℝ) ≤ X.M' := by exact_mod_cast hM'
  have hMbig : (X.M' : ℝ) ≤ X.big := (Nat.cast_le.mpr hM).trans hbig
  have hsum : (X.M' : ℝ) + polyRadius r ≤ X.big*(1+polyRadius r) := by
    have h := mul_le_mul_of_nonneg_right (hm'.trans hMbig) (Nat.cast_nonneg (polyRadius r))
    linarith
  have hr : 2*(R : ℝ)+1 ≤ (6*C+3)*X.big*(1+polyRadius r) := by
    have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 6*C by positivity)
    have h₁ : (1 : ℝ) ≤ X.big*(1+polyRadius r) := by
      exact one_le_mul_of_one_le_of_one_le (hm'.trans hMbig)
        (by linarith [Nat.cast_nonneg (α := ℝ) (polyRadius r)])
    nlinarith
  calc
    _ ≤ (2*(R : ℝ)+1)^2 * (20*(L : ℝ)+1)^2 := by exact_mod_cast hcard
    _ ≤ ((6*C+3)*X.big*(1+polyRadius r))^2 * (20*(L : ℝ)+1)^2 := by gcongr
    _ = _ := by ring

theorem exponential_budget {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    (1+R)^2 ≤ (1+8/σ)^2 * Real.exp (σ*R/4) := by
  have h : 1+R ≤ (1+8/σ)*(1+σ*R/8) := by
    calc
      _ ≤ 1+R+(8/σ+σ*R/8) := le_add_of_nonneg_right (by positivity)
      _ = _ := by field_simp; ring
  have he' : 1+σ*R/8 ≤ Real.exp (σ*R/8) := by
    simpa [add_comm] using Real.add_one_le_exp (σ*R/8)
  have he := h.trans (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1+8/σ))
  calc
    _ ≤ ((1+8/σ)*Real.exp (σ*R/8))^2 := pow_le_pow_left₀ (by positivity) he 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

end SigmaModel.ExpPolynomialTerms

