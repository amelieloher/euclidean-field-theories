module

public import SigmaModel.Proofs.Spin.Covariance.NearPoint
public import SigmaModel.Proofs.Spin.Covariance.LevelGeometry

/-! L3673–L3698. The near companion covariance, averaged over the
coarse marginal, compared with the folded leading bilinear form. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory ProbabilityTheory SpinContraction SpinPredictionBounds SpinLinearBounds
open SpinSource ObsTorus
open scoped ENNReal Matrix

/-- The covariance scale for the companions, including transfer, chart
expansion, and the small probability of bad outputs. -/
theorem near_average_companion {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (φ : ℝ → ℝ)
    (hg : g = fun _ => ordinaryGrid φ L)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (η B K c Cd rate M : ℝ)
    (H : NearLevel b φ D η (1+2*B) K c)
    (Htr : StepCovarianceTransfer X g b β D Cd rate M)
    (hη : 0 < η) (hB : 0 < B) (hK : 0 ≤ K) (hCd : 0 ≤ Cd) (hM : 0 ≤ M)
    (hb : 1 < b i) (hb' : 1 < b (i+1)) (hhalf : b i/2 ≤ b (i+1))
    (hr : L ≤ spinRadius 1 (b i)) (hDb : D.b = b i) (hσ : 0 < D.σ)
    (hclip : |spinNoise (b i)| * (2*D.σ^20) ≤ 1/2)
    (μ : Measure (Config (X.Grp (i+1)) n)) [IsProbabilityMeasure μ]
    (π : Kernel (Config (X.Grp (i+1)) n) (Config (X.Grp i) n)) [IsMarkovKernel π]
    (hμ : μ = X.locMarginal g b β (i+1)) (hπ : π = LocHistoryProof.bayesKernel X g b β i)
    (o o' : Lattice) (x : spinWindow o (spinRadius 1 (b i)))
    (y : spinWindow o' (spinRadius 1 (b i))) (hx : x.1 = o)
    (p q : Lattice → ℝ)
    (A : NearPairRows (L := L) (X.per i) (g i) o o' x y p q η (1+2*B))
    (hnear : (X.per i).dist ((X.per i).proj o) ((X.per i).proj o') ≤
      (spinRadius 1 (b i):ℝ)/2)
    (hp : StarLe η o p B) (hpm : HasSum p 1)
    (Ch : ℝ) (hCh : 0 ≤ Ch)
    (Hcomp : ∀ {I : Type} [Fintype I] [DecidableEq I] (t : I → ℝ),
      (∑ u, |t u|) ≤ 1+2*B →
      SpinCOne (spinLinear (n := n) 1 t) ∧
        (∀ v : Config I n, ‖spinLinear 1 t (ambientConfig v)‖ ≤ 1) ∧
        ∀ v u, spinSiteDeriv (spinLinear (n := n) 1 t) v u ≤ ENNReal.ofReal (Ch*|t u|))
    (T₀ Kp Kl : ℝ) (hT₀ : 0 ≤ T₀) (_hKp : 0 ≤ Kp) (hKl : 0 ≤ Kl)
    (hpoly : ∀ s ≥ 0, (1+s)^2 ≤ Kp*Real.exp (c*s))
    (hlead : |spinNoise (b i)^2*((n:ℝ)-1)*
      (∑ u, ∑ v, A.fineFirst u*D.ops.cov u v*A.fineSecond v)| ≤ Kl) :
    let S' := spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))
    let ν := μ.map (spinRestrict (X.per (i+1)) S')
    let Y : S' := ⟨(g i).index o,spinWindow_centre _ _⟩
    let r := (X.per i).dist ((X.per i).proj o) ((X.per i).proj o')
    let F := spinLinear (n := n) 1 (spinSharp x (spinRadius 1 (b i)) p)
    let G := spinLinear (n := n) 1 (spinSharp y (spinRadius 1 (b i)) q)
    let f := fun v => F (ambientConfig (spinRestrict (X.per i) _ v))
    let h := fun v => G (ambientConfig (spinRestrict (X.per i) _ v))
    let lead := spinNoise (b i)^2*((n:ℝ)-1)*
      (∑ u, ∑ v, A.fineFirst u*D.ops.cov u v*A.fineSecond v)
    Integrable (fun v => (spinSize Y (b (i+1)) 1 v).toReal^6) ν →
    (∫ v, (spinSize Y (b (i+1)) 1 v).toReal^6 ∂ν) ≤ T₀ →
    ν {v | ¬ spinGood (b (i+1)) (1/2) v} ≤ ENNReal.ofReal ((b (i+1))^(-M)) →
    |(∫ V, spinContractedCovariance (π V) f h ∂μ)-lead| ≤
      K*(Kp*T₀+1)*spinNoise (b i)^4/(1+r)^2+
      ((Fintype.card (Fin 1 → Fin n) : ℝ)*(3+4*(Ch*(1+2*B)))*Cd+Kl*2^M)*
        (b i)^(-M) := by
  classical
  intro S' ν Y r F G f h lead hi hI htail
  let S := spinWindow o (spinRadius 1 (b i))
  let F' := spinLinear (n := n) 1 (spinSharp x (spinRadius 1 (b i)) p)
  let G' := spinLinear (n := n) 1 A.second
  have hma := sharp_abs (r := (spinRadius 1 (b i):ℝ)) x hη (by rwa [hx]) hpm
  have hmb : (∑ v, |A.second v|) ≤ 1+2*B :=
    (Finset.sum_le_sum (fun v _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hη.le (euclNorm_nonneg _))))).trans A.secondBudget
  obtain ⟨hF,hFB,hFd⟩ := Hcomp (spinSharp x _ p) hma
  obtain ⟨hG,hGB,hGd⟩ := Hcomp A.second hmb
  have hB' (v : Config S n) : ‖F' (ambientConfig v)‖ ≤ 1 ∧
      ‖G' (ambientConfig v)‖ ≤ 1 := ⟨hFB v,hGB v⟩
  have hder (v : Config S n) (u : S) :
      spinSiteDeriv F' v u ≤ ENNReal.ofReal (Ch*(1+2*B)) ∧
      spinSiteDeriv G' v u ≤ ENNReal.ofReal (Ch*(1+2*B)) := by
    exact ⟨(hFd v u).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ u)).trans hma) hCh)),
      (hGd v u).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ u)).trans hmb) hCh))⟩
  have hread : (fun v : Config (X.Grp i) n => G' (ambientConfig (spinRestrict (X.per i) S v))) =
      h := by
    funext v
    unfold G' h G spinLinear
    change (selector ‖∑ u, A.second u • (v ((X.per i).proj u.1) : Amb n)‖ •
      harmonic 1 (∑ u, A.second u • (v ((X.per i).proj u.1) : Amb n))) = _
    rw [A.secondRead (fun u => (v u : Amb n))]
    rfl
  let Q := nearPrediction X g b D o F' G'
  obtain ⟨_,hQi,hTr⟩ := near_transfer_covariance Htr hCd (by linarith) μ π hμ hπ
    o F' G' hF hG hB' (Ch*(1+2*B)) (by positivity) hder
  change |(∫ V, spinContractedCovariance (π V) f
      (fun v => G' (ambientConfig (spinRestrict (X.per i) S v))) ∂μ) -
        ∫ V, Q V ∂μ| ≤ _ at hTr
  rw [hread] at hTr
  let W := fun V : Config (X.Grp (i+1)) n =>
    (spinSize Y (b (i+1)) 1 (spinRestrict (X.per (i+1)) S' V)).toReal^6
  let bad := {V : Config (X.Grp (i+1)) n | ¬ spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V)}
  obtain ⟨hbad,hWi,hW,hbadB⟩ := output_moment_pullback (X.per (i+1)) ((g i).index o)
    (b (i+1)) μ (by linarith) T₀ M hi hI htail
  have hr₀ : 0 ≤ r := Tools.dist_nonneg _ _ _
  have hpoint (V) (hV : V ∉ bad) : |Q V-lead| ≤
      (K*spinNoise (b i)^4*Real.exp (-c*r))*W V+K*spinNoise (b i)^4/(1+r)^2 := by
    have hgood : spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) :=
      not_not.mp hV
    have hp := near_point_rows X g b φ hg D η (1+2*B) K c H
      (lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne L)) hr) hDb hσ hclip o o' x y hx p q A
      hnear hF hG hB' V hgood
    exact hp.trans_eq (by dsimp only [W]; ring)
  have hz (V) (hV : V ∈ bad) : Q V = 0 := nearPrediction_bad X g b D o F' G' V hV
  have hAv := average_near_error μ Q W bad hbad hQi hWi T₀ ((b (i+1))^(-M))
    (K*spinNoise (b i)^4*Real.exp (-c*r)) (K*spinNoise (b i)^4/(1+r)^2) Kl lead
    (by positivity) (by positivity) hKl (fun _ => by dsimp [W]; positivity) hW hbadB hlead
    hpoint hz
  have hExp : Real.exp (-c*r) ≤ Kp/(1+r)^2 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (1+r)^2)).2
    simpa only [one_mul] using hpoly r hr₀
  have htail' : (b (i+1))^(-M) ≤ 2^M*(b i)^(-M) := by
    calc
      _ ≤ (b i/2)^(-M) := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      _ = _ := by rw [Real.div_rpow (by linarith) (by norm_num),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul,mul_comm]
  rw [show (∫ V, spinContractedCovariance (π V) f h ∂μ)-lead =
    ((∫ V, spinContractedCovariance (π V) f h ∂μ)-∫ V, Q V ∂μ)+
      ((∫ V, Q V ∂μ)-lead) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hTr hAv).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp (show 0 ≤ K*spinNoise (b i)^4 by positivity)) hT₀
  have h₂ := mul_le_mul_of_nonneg_left htail' hKl
  calc
    _ ≤ (Fintype.card (Fin 1 → Fin n) : ℝ)*(3+4*(Ch*(1+2*B)))*Cd*(b i)^(-M)+
        (K*spinNoise (b i)^4*(Kp/(1+r)^2)*T₀+K*spinNoise (b i)^4/(1+r)^2+
          Kl*(2^M*(b i)^(-M))) :=
      add_le_add_right (add_le_add (add_le_add_left h₁ _) h₂) _
    _ = _ := by ring

end SigmaModel.SpinCovarianceProof
