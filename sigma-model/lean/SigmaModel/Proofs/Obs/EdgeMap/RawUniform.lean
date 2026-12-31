module

public import SigmaModel.Proofs.Obs.EdgeMap.RawIdentities
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! Uniform raw edge-map construction, L952–L982. -/

public section

namespace SigmaModel.ObsEdgeMap

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- Common pointwise bounds for prediction, residual, stream, and coarse path. -/
theorem raw_uniform (A : ℕ → ℝ) (F : FormClass) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∃ ℓ₀ : ℕ,
      ∀ H : Input A F c B, ℓ₀ ≤ H.g.side → ∀ ι : EdgeCoef, ι.DistLe 0 c B →
        kerMul (edgeKer H.β') (edgeKer ι) = kerOne →
        (kerMul (kerT (H.rawMap ι)) (gradKer unitStep) =
          kerMul (gradKer unitStep) H.g.avg) ∧
        (kerMul (kerMul (H.rawMap ι) (edgeKer H.β')) (gradKer unitStep) =
          kerMul (kerMul (edgeKer H.β) (gradKer unitStep)) (H.g.pred H.C)) ∧
        ∀ ds : List (Fin 2), ds.length ≤ 1 → ∀ x i f,
          |latticeDiff ds (fun z => H.rawMap ι (z,i) f) x| ≤
            M/(H.g.side : ℝ)^(ds.length+1)*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)) := by
  obtain ⟨p,b,L,hp,hb,hpred⟩ := Prediction.proof A F
  let r := min p c
  let u := r/2
  let a := u/10
  have hr : 0 < r := lt_min hp hc
  have hu : 0 < u := half_pos hr
  have ha : 0 < a := by dsimp [a]; positivity
  have hrc : r ≤ c := min_le_right _ _
  have hrp : r ≤ p := min_le_left _ _
  have har : a ≤ r := by dsimp [a,u]; linarith
  obtain ⟨R,hR,hres⟩ := residual_uniform A F hr.le hrc hB hb
  let G := R*(1+2/r)*Real.exp r
  let J := (2*Real.exp u)^2*b*G*(4/u)*
    (Real.exp (u/4)*∑' y : Lattice, Real.exp (-(u/4)*euclNorm y))^2
  let M := Real.exp (13*a)*max 1 (max (A 2) (A 3))+B*J*Real.exp a
  have hG : 0 < G := by dsimp [G]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨a,M,ha,hM,L,?_⟩
  intro H hL ι hi hinv
  obtain ⟨hPk,hmass,_⟩ := hpred H.g H.grid hL H.κ H.C H.form H.cov
  have hP (ds : List (Fin 2)) (hds : ds.length ≤ 3) (x Y : Lattice) :
      |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
        b/(H.g.side : ℝ)^ds.length*Real.exp (-r*(H.g.centreDist x Y/H.g.side)) := by
    refine (pointwise_of_kernelLe (hPk ds hds) x Y).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hrp)
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) (by positivity)
  have hRe := hres H hP
  have hR0 (x : Lattice) (i : Fin 2) (Y : Lattice) :
      |H.residual (x,i) Y| ≤ R/H.g.side*Real.exp (-r*(H.g.centreDist x Y/H.g.side)) := by
    simpa only [latticeDiff,List.length_nil,zero_add,pow_one] using hRe [] (by simp) x i Y
  have hGe := H.Γ_exp hc.le hr hR.le hRe
  have hPe (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x Y : Lattice) :
      |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
        b*(H.g.side : ℝ)⁻¹^ds.length*Real.exp (-u*(H.g.centreDist x Y/H.g.side)) := by
    rw [inv_pow,← div_eq_mul_inv]
    refine (hP ds (by omega) x Y).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have hd' : 0 ≤ H.g.centreDist x Y/H.g.side := div_nonneg (Real.sqrt_nonneg _)
      (Nat.cast_nonneg _)
    dsimp [u]
    nlinarith only [mul_nonneg hr.le hd']
  have hJe (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x : Lattice) (f : EdgeOf Lattice) :
      |latticeDiff ds (fun z => H.J z f) x| ≤
        J/(H.g.side : ℝ)^ds.length*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)) := by
    have hG' (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x Y : Lattice) :
        |latticeDiff ds (fun z => H.Γ z Y) x| ≤
          G*(H.g.side : ℝ)⁻¹^ds.length*Real.exp (-u*(H.g.centreDist x Y/H.g.side)) := by
      simpa only [inv_pow,← div_eq_mul_inv,G,u] using hGe ds hds x Y
    have h := H.J_exp hu (s := (H.g.side : ℝ)⁻¹) (by positivity) hb.le hG.le
      hPe hG' ds hds x f
    simpa only [inv_pow,← div_eq_mul_inv,J,a] using h
  have hMass := H.Γ_mass_zero hc.le hr hR.le hR0
    (H.residual_row_zero hc.le hmass) (H.residual_column_zero hc hr hrc hb.le hB.le hP)
  have hs := H.J_summable hu hb.le hG.le
    (fun x Y => by simpa [latticeDiff] using hPe [] (by simp) x Y)
    (fun x Y => by simpa [latticeDiff,G,u] using hGe [] (by simp) x Y)
  have hcurl (x : Lattice) (i : Fin 2) (f : EdgeOf Lattice) :
      |curlAdj H.J (x,i) f| ≤
        (J*Real.exp a/H.g.side)*Real.exp (-a*(H.g.centreDist x f.1/H.g.side)) := by
    have h := curlAdj_exp H.grid.lawful ha.le (s := (H.g.side : ℝ)⁻¹) (by positivity)
      hJ H.J (fun ds hds x f => by
        simpa only [inv_pow,← div_eq_mul_inv] using hJe ds hds x f) [] (by simp) x i f
    simpa only [latticeDiff,List.length_nil,zero_add,pow_one,← div_eq_mul_inv] using h
  have hJa := H.curl_abs ha (by positivity) (fun x f => hcurl x 0 f)
    (fun x f => hcurl x 1 f)
  obtain ⟨he₁,he₂⟩ := H.raw_identities hc.le hr hR.le hR0 hmass hMass hs hJa hi hinv
  refine ⟨he₁,he₂,?_⟩
  intro ds hds x i f
  refine (H.raw_exp ha.le (har.trans hrc) hJ hi hJe ds hds x i f).trans ?_
  have hA : max 1 (A (ds.length+2)) ≤ max 1 (max (A 2) (A 3)) := by
    apply max_le (le_max_left _ _)
    have he : ds.length=0 ∨ ds.length=1 := by omega
    rcases he with h|h
    · simp only [h,zero_add]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · simp only [h]
      exact (le_max_right _ _).trans (le_max_right _ _)
  dsimp only [M]
  gcongr

end SigmaModel.ObsEdgeMap
