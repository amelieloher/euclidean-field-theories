module

public import SigmaModel.Proofs.Obs.EdgeMap.RawMap
public import SigmaModel.Proofs.Obs.EdgeMap.CurlBounds
public import SigmaModel.Proofs.Obs.EdgeMap.Pointwise

/-! Localized estimates for the unsymmetrized correction, L978–L982. -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

open ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

theorem fine_back_shift_exp {g : StepGrid} (hg : g.IsLawful) {a : ℝ} (ha : 0 ≤ a)
    (x Y : Lattice) (i : Fin 2) :
    Real.exp (-a*(g.centreDist (x-unitStep i) Y/g.side)) ≤
      Real.exp a * Real.exp (-a*(g.centreDist x Y/g.side)) := by
  have h := fine_triangle hg x (x-unitStep i) Y
  rw [show x-(x-unitStep i) = unitStep i by abel] at h
  have hi : euclNorm (unitStep i) = 1 := by
    fin_cases i <;> simp [euclNorm,unitStep]
  rw [hi] at h
  have hs : (1:ℝ) ≤ g.side := by exact_mod_cast Nat.succ_le_of_lt hg.side_pos
  have hd : (1:ℝ)/g.side ≤ 1 := (div_le_one (by linarith : (0:ℝ)<g.side)).mpr hs
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (show g.centreDist x Y/g.side ≤
    1+g.centreDist (x-unitStep i) Y/g.side by linarith) ha]

theorem curlAdj_exp {g : StepGrid} (hg : g.IsLawful) {a s d : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hd : 0 ≤ d) (J : Lattice → EdgeOf Lattice → ℝ)
    (hJ : ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x f,
      |latticeDiff ds (fun z => J z f) x| ≤
        d*s^ds.length*Real.exp (-a*(g.centreDist x f.1/g.side)))
    (ds : List (Fin 2)) (hds : ds.length ≤ 1) (x : Lattice) (i : Fin 2)
    (f : EdgeOf Lattice) :
    |latticeDiff ds (fun z => curlAdj J (z,i) f) x| ≤
      (d*Real.exp a)*s^(ds.length+1)*Real.exp (-a*(g.centreDist x f.1/g.side)) := by
  rw [curlAdj_diff_abs]
  have h := hJ ((1-i)::ds) (by simp; omega) (x-unitStep (1-i)) f
  simp only [List.length_cons] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (fine_back_shift_exp hg ha x f.1 (1-i))
    (by positivity : 0 ≤ d*s^(ds.length+1))).trans_eq (by ring))

theorem Input.curl_translate (H : Input A F c B) (e f : EdgeOf Lattice) (Z : Lattice) :
    curlAdj H.J (edgeShift (H.g.mat *ᵥ Z) e) (edgeShift Z f) = curlAdj H.J e f := by
  rcases e with ⟨x,i⟩
  simp only [edgeShift_apply,curlAdj]
  have h (j : Fin 2) : x + H.g.mat *ᵥ Z - unitStep j =
      x-unitStep j+H.g.mat *ᵥ Z := by abel
  simp only [h,H.J_translate]

theorem Input.raw_translate (H : Input A F c B) (ι : EdgeCoef)
    (e f : EdgeOf Lattice) (Z : Lattice) :
    H.rawMap ι (edgeShift (H.g.mat *ᵥ Z) e) (edgeShift Z f) = H.rawMap ι e f := by
  unfold Input.rawMap
  have h := preMap_translate H.g e f Z
  change preMap H.g (edgeShift (H.g.mat *ᵥ Z) e) (edgeShift Z f) = _ at h
  rw [h]
  congr 1
  exact kerMul_covariant (curlAdj H.J) (edgeKer ι) (edgeShift (H.g.mat *ᵥ Z))
    (edgeShift Z) (edgeShift Z) (fun e f => H.curl_translate e f Z)
    (edgeKer_translate ι Z) e f

theorem Input.curl_abs (H : Input A F c B) {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hJ : ∀ x f, |curlAdj H.J (x,0) f| ≤ d*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)))
    (hJ' : ∀ x f, |curlAdj H.J (x,1) f| ≤ d*Real.exp (-a*(H.g.centreDist x f.1/H.g.side))) :
    AbsBound (curlAdj H.J) := by
  have hk := coarse_kernel_of_pointwise H.grid.lawful (a := a/2) (half_pos ha) hd
    (curlAdj H.J) (fun x f => by
      rw [show 2*(a/2) = a by ring]
      rcases x with ⟨x,i⟩
      fin_cases i
      · exact hJ x f
      · exact hJ' x f) (fun e f Z => H.curl_translate e f Z)
  exact AbsBound.of_weighted (half_pos ha).le
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hk

/-- A right multiplier preserves the derivative bounds of a fine-to-coarse kernel. -/
theorem Input.right_exp (H : Input A F c B) {a d : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hd : 0 ≤ d) {ι : EdgeCoef}
    (hi : ι.DistLe 0 c B) (U : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    (hU : ∀ ds : List (Fin 2), ds.length ≤ 1 → ∀ x i f,
      |latticeDiff ds (fun z => U (z,i) f) x| ≤
        d/(H.g.side : ℝ)^(ds.length+1)*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)))
    (ds : List (Fin 2)) (hds : ds.length ≤ 1) (x : Lattice) (i : Fin 2)
    (f : EdgeOf Lattice) :
    |latticeDiff ds (fun z => kerMul U (edgeKer ι) (z,i) f) x| ≤
      B*(d/(H.g.side : ℝ)^(ds.length+1))*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)) := by
  have hu (e f : EdgeOf Lattice) : |U e f| ≤ d/H.g.side := by
    refine (hU [] (by simp) e.1 e.2 f).trans ?_
    simp only [List.length_nil,zero_add,pow_one]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))))
  have hk : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1))
      a (edgeKer ι) B B := kernelLe_mono
    (fun _ _ => Real.sqrt_nonneg _) hac le_rfl le_rfl (lift_kernel_bound hi)
  have hι : AbsBound (edgeKer ι) := lift_abs (ha.trans hac) hi
  rw [rightConv_diff U (edgeKer ι) hι ds x i f hu]
  let W : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
    fun e v => latticeDiff ds (fun z => U (z,e.2) v) e.1
  change |kerMul W (edgeKer ι) (x,i) f| ≤ _
  exact @right_product_pointwise (EdgeOf Lattice) (EdgeOf Lattice) (EdgeOf Lattice)
    W (edgeKer ι) (fun e v => H.g.centreDist e.1 v.1/H.g.side)
    (fun v f => euclNorm (v.1-f.1)) (fun e f => H.g.centreDist e.1 f.1/H.g.side)
    a B B (d/(H.g.side : ℝ)^(ds.length+1)) ha (by positivity) hk
    (fun e v => hU ds hds e.1 e.2 v)
    (fun e v f => coarse_triangle H.grid.lawful e.1 v.1 f.1) (x,i) f

/-- The inverse multiplier does not cost a fine derivative or a coarse decay rate. -/
theorem Input.raw_exp (H : Input A F c B) {a d : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hd : 0 ≤ d) {ι : EdgeCoef}
    (hi : ι.DistLe 0 c B)
    (hJ : ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x f,
      |latticeDiff ds (fun z => H.J z f) x| ≤
        d/(H.g.side : ℝ)^ds.length*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)))
    (ds : List (Fin 2)) (hds : ds.length ≤ 1) (x : Lattice) (i : Fin 2)
    (f : EdgeOf Lattice) :
    |latticeDiff ds (fun z => H.rawMap ι (z,i) f) x| ≤
      (Real.exp (13*a)*max 1 (A (ds.length+2))+B*d*Real.exp a)/
        (H.g.side : ℝ)^(ds.length+1)*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)) := by
  have hC (es : List (Fin 2)) (hes : es.length ≤ 1) (z : Lattice) (j : Fin 2)
      (v : EdgeOf Lattice) :
      |latticeDiff es (fun z => curlAdj H.J (z,j) v) z| ≤
        (d*Real.exp a)/(H.g.side : ℝ)^(es.length+1) *
          Real.exp (-a*(H.g.centreDist z v.1/H.g.side)) := by
    simpa only [inv_pow, ← div_eq_mul_inv] using
      curlAdj_exp H.grid.lawful ha (s := (H.g.side : ℝ)⁻¹) (by positivity) hd H.J
        (fun ds hds x f => by simpa only [inv_pow, ← div_eq_mul_inv] using hJ ds hds x f)
        es hes z j v
  have hb := H.right_exp ha hac (by positivity : 0 ≤ d*Real.exp a) hi
    (curlAdj H.J) hC ds hds x i f
  simp only [Input.rawMap,latticeDiff_add]
  exact (abs_add_le _ _).trans ((add_le_add
    (preMap_exp_bound H.grid ha ds (by omega) x i f) hb).trans_eq (by ring))

end SigmaModel.ObsEdgeMap

