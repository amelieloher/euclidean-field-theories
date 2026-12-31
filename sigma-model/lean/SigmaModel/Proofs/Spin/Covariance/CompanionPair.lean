module

public import SigmaModel.Proofs.Spin.Covariance.NearCompanion
public import SigmaModel.Proofs.Spin.Covariance.CompareLevel
public import SigmaModel.Proofs.Spin.Covariance.FarPair

/-! L3673–L3702. Near and far companion estimates with the same
uniform leading term and the same strength threshold. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory ProbabilityTheory SpinContraction SpinPredictionBounds SpinLinearBounds
open SpinSource ObsTorus
open scoped ENNReal Matrix

/-- The level-independent constants used in the mixed companion estimate. -/
@[expose] noncomputable def companionBudget (n : ℕ) (B V Ch Cd K Kp T M : ℝ) : ℝ :=
  1+K*(Kp*T+1)+(Fintype.card (Fin 1 → Fin n) : ℝ)*(3+4*(Ch*(1+2*B)))*Cd+
    ((n:ℝ)-1)*V*(1+2*B)^2*2^M+
    ((n:ℝ)-1)*(2*V*(1+2*B)^2+2*V*(1+3*B)*B)+
    (Fintype.card (Fin 1 → Fin n) : ℝ)*(Cd*(Ch*(1+2*B))^2+2*Cd*(1+Ch*(1+2*B)))+
    ((n:ℝ)-1)*V*B^2

/-- The pair data at a level, including all estimates needed for the near/far
case distinction. -/
structure CompanionLevel {L n i : ℕ} [NeZero L] (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (φ : ℝ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (C : Lattice → Lattice → ℝ)
    (η B V Ch Cd K Kp T₀ rate c M : ℝ) : Prop where
  grid : g = fun _ => ordinaryGrid φ L
  lawful : (g i).IsLawful
  side : (g i).side = L
  radius : L ≤ spinRadius 1 (b i)
  near : NearLevel b φ D η (1+2*B) K c
  transfer : StepCovarianceTransfer X g b β D Cd rate M
  strength : 1 < b i
  strength' : 1 < b (i+1)
  half : b i/2 ≤ b (i+1)
  auxStrength : D.b = b i
  sigma : 0 < D.σ
  clip : |spinNoise (b i)| * (2*D.σ^20) ≤ 1/2
  cov : KernelLe (fun x y => euclNorm (x-y)) η C V V
  block : ∀ x y Z, C (x+(g i).mat *ᵥ Z) (y+(g i).mat *ᵥ Z) = C x y
  auxCov : D.ops.cov = foldKernel ((spinAux L (spinRadius 1 (b i))).per 0).lift
    ((spinAux L (spinRadius 1 (b i))).per 0).proj C
  long : (X.per i).Long (24*(spinRadius 1 (b i):ℝ))
  tail : Real.exp (-η*((spinRadius 1 (b i):ℝ)/10)) ≤ (b i)^(-M)
  separated : Real.exp (-rate*(spinRadius 1 (b i):ℝ)/(D.σ^6*5)) ≤ (b i)^(-M)
  poly : ∀ s ≥ 0, (1+s)^2 ≤ Kp*Real.exp (c*s)
  companion : ∀ {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ),
    (∑ u, |p u|) ≤ 1+2*B →
    SpinCOne (spinLinear (n := n) 1 p) ∧
      (∀ v : Config I n, ‖spinLinear 1 p (ambientConfig v)‖ ≤ 1) ∧
      ∀ v u, spinSiteDeriv (spinLinear (n := n) 1 p) v u ≤ ENNReal.ofReal (Ch*|p u|)
  moment : ∀ o : Lattice,
    let S := spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))
    let ν := (X.locMarginal (n := n) g b β (i+1)).map (spinRestrict (X.per (i+1)) S)
    let Y : S := ⟨(g i).index o,spinWindow_centre _ _⟩
    Integrable (fun v => (spinSize Y (b (i+1)) 1 v).toReal^6) ν ∧
    (∫ v, (spinSize Y (b (i+1)) 1 v).toReal^6 ∂ν) ≤ T₀ ∧
    ν {v | ¬ spinGood (b (i+1)) (1/2) v} ≤ ENNReal.ofReal ((b (i+1))^(-M))

/-- Uniform estimate of the actual mixed companion covariance, valid for
both possible separations of the centres. -/
theorem companion_pair_error {L n i : ℕ} [NeZero L] (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (φ : ℝ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (C : Lattice → Lattice → ℝ)
    (η B V Ch Cd K Kp T₀ rate c M : ℝ)
    (H : CompanionLevel X g b β φ D C η B V Ch Cd K Kp T₀ rate c M)
    (hn : 3 ≤ n) (hη : 0 < η) (hB : 0 < B) (hV : 0 ≤ V) (hCh : 0 ≤ Ch)
    (hCd : 0 ≤ Cd) (hK : 0 ≤ K) (hKp : 0 ≤ Kp) (hT₀ : 0 ≤ T₀) (hrate : 0 ≤ rate)
    (hM : 0 ≤ M)
    (μ : Measure (Config (X.Grp (i+1)) n)) [IsProbabilityMeasure μ]
    (π : Kernel (Config (X.Grp (i+1)) n) (Config (X.Grp i) n)) [IsMarkovKernel π]
    (ν : Measure (Config (X.Grp i) n)) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving Prod.snd (μ ⊗ₘ π) ν)
    (hμ : μ = X.locMarginal g b β (i+1)) (hπ : π = LocHistoryProof.bayesKernel X g b β i)
    {Γ : Type} [AddGroup Γ] (P : PeriodQuotient Γ Lattice (X.Grp i))
    (hproj : P.proj = (X.per i).proj) (hlift : P.lift = (X.per i).lift)
    (hCi : P.Invariant P C)
    (o o' : Lattice) (x : spinWindow o (spinRadius 1 (b i)))
    (y : spinWindow o' (spinRadius 1 (b i))) (hx : x.1 = o) (hy : y.1 = o')
    (p q : Lattice → ℝ) (hp : StarLe η o p B) (hq : StarLe η o' q B)
    (hpm : HasSum p 1) (hqm : HasSum q 1) :
    let T := X.per i
    let r := T.dist (T.proj o) (T.proj o')
    let f := fun v => spinLinear (n := n) 1 (spinSharp x (spinRadius 1 (b i)) p)
      (ambientConfig (spinRestrict T _ v))
    let h := fun v => spinLinear (n := n) 1 (spinSharp y (spinRadius 1 (b i)) q)
      (ambientConfig (spinRestrict T _ v))
    let lead := spinNoise (b i)^2*((n:ℝ)-1)*
      (∑ u : X.Grp i, ∑ v : X.Grp i, (∑' z : {z // T.proj z = u}, p z.1)*
        foldKernel T.lift T.proj C u v*(∑' z : {z // T.proj z = v}, q z.1))
    |(∫ V, spinContractedCovariance (π V) f h ∂μ)-lead| ≤
      companionBudget n B V Ch Cd K Kp T₀ M*
        (spinNoise (b i)^4/(1+r)^2+(b i)^(-M)) := by
  classical
  intro T r f h lead
  let R := spinRadius 1 (b i)
  let τ := (b i)^(-M)
  let s := spinNoise (b i)^4/(1+r)^2
  let D₀ := (Fintype.card (Fin 1 → Fin n) : ℝ)
  let mass := 1+2*B
  have hτ : 0 ≤ τ := Real.rpow_nonneg (by linarith [H.strength] : 0 ≤ b i) _
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hg : 0 ≤ spinNoise (b i) := (noise_pos (by linarith [H.strength])).le
  have hg₁ : spinNoise (b i) ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr H.strength.le)
  have hg₂ : spinNoise (b i)^2 ≤ 1 := pow_le_one₀ hg hg₁
  have hn₁ : 0 ≤ (n:ℝ)-1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  let a := K*(Kp*T₀+1)
  let e := D₀*(3+4*(Ch*mass))*Cd+((n:ℝ)-1)*V*mass^2*2^M+
    ((n:ℝ)-1)*(2*V*mass^2+2*V*(1+3*B)*B)
  let far := D₀*(Cd*(Ch*mass)^2+2*Cd*(1+Ch*mass))+((n:ℝ)-1)*V*B^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : 0 ≤ e := by dsimp [e,mass,D₀]; positivity
  have hfar₀ : 0 ≤ far := by dsimp [far,mass,D₀]; positivity
  have hsum : companionBudget n B V Ch Cd K Kp T₀ M = 1+a+e+far := by
    dsimp [companionBudget,a,e,far,mass,D₀]; ring
  change |(∫ V, spinContractedCovariance (π V) f h ∂μ)-lead| ≤ _*(s+τ)
  rw [hsum]
  by_cases hnear : r ≤ (R:ℝ)/2
  · obtain ⟨A⟩ := near_pair_rows (L := L) T (g i) o o' x y hx hy p q η B hη hp hq
      hpm hqm hnear
    let Klead := ((n:ℝ)-1)*V*mass^2
    let leadA := spinNoise (b i)^2*((n:ℝ)-1)*
      (∑ u, ∑ v, A.fineFirst u*D.ops.cov u v*A.fineSecond v)
    have hmass₁ := exp_row_abs _ A.fineFirst η mass hη.le
      (Tools.dist_nonneg _ _) A.fineFirstBudget
    have hmass₂ := exp_row_abs _ A.fineSecond η mass hη.le
      (Tools.dist_nonneg _ _) A.fineSecondBudget
    have hCb (u v : (spinAux L R).Grp 0) : |D.ops.cov u v| ≤ V := by
      rw [H.auxCov]
      exact folded_entry_bound _ η V hη.le C H.cov u v
    have hLb := near_leading_bound A.fineFirst A.fineSecond D.ops.cov mass V
      (by dsimp [mass]; positivity) hV hmass₁ hmass₂ hCb
    have hLead : |leadA| ≤ Klead := by
      dsimp [leadA,Klead]
      rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) hn₁)]
      calc
        _ ≤ spinNoise (b i)^2*((n:ℝ)-1)*(V*mass^2) :=
          mul_le_mul_of_nonneg_left hLb (by positivity)
        _ = spinNoise (b i)^2*(((n:ℝ)-1)*(V*mass^2)) := by ring
        _ ≤ 1*(((n:ℝ)-1)*(V*mass^2)) :=
          mul_le_mul_of_nonneg_right hg₂ (by positivity)
        _ = _ := by ring
    have hmoment := H.moment o
    rw [← hμ] at hmoment
    have hav := near_average_companion X g b β φ H.grid D η B K c Cd rate M H.near H.transfer
      hη hB hK hCd hM H.strength H.strength' H.half H.radius H.auxStrength H.sigma H.clip
      μ π hμ hπ o o' x y hx p q A hnear hp hpm Ch hCh H.companion T₀ Kp Klead
      hT₀ hKp (by dsimp [Klead,mass]; positivity) H.poly hLead
      hmoment.1 hmoment.2.1 hmoment.2.2
    have hcomp := near_leading_compare T P hproj hlift H.long (g i) H.lawful H.side H.radius
      o o' x y hx hy p q η B V hη hB.le hV hp hq hpm A hnear C H.cov hCi H.block τ H.tail
    have hLc : |leadA-lead| ≤ ((n:ℝ)-1)*(2*V*mass^2+2*V*(1+3*B)*B)*τ := by
      dsimp only [leadA,lead]
      rw [H.auxCov,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) hn₁)]
      calc
        _ ≤ spinNoise (b i)^2*((n:ℝ)-1)*((2*V*mass^2+2*V*(1+3*B)*B)*τ) :=
          mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = spinNoise (b i)^2*(((n:ℝ)-1)*((2*V*mass^2+2*V*(1+3*B)*B)*τ)) := by ring
        _ ≤ 1*(((n:ℝ)-1)*((2*V*mass^2+2*V*(1+3*B)*B)*τ)) :=
          mul_le_mul_of_nonneg_right hg₂ (by positivity)
        _ = _ := by ring
    change |(∫ V, spinContractedCovariance (π V) f h ∂μ)-leadA| ≤ _ at hav
    rw [show (∫ V, spinContractedCovariance (π V) f h ∂μ)-lead =
      ((∫ V, spinContractedCovariance (π V) f h ∂μ)-leadA)+(leadA-lead) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hav hLc).trans ?_)
    calc
      _ = a*s+e*τ := by dsimp [s,τ,a,e,D₀,mass,Klead]; ring
      _ ≤ (a+e)*(s+τ) := by
        rw [add_mul,mul_add,mul_add]
        linarith only [mul_nonneg ha hτ,mul_nonneg he hs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hs hτ)
  · have hfar : (R:ℝ)/2 < r := lt_of_not_ge hnear
    let F := spinLinear (n := n) 1 (spinSharp x R p)
    let G := spinLinear (n := n) 1 (spinSharp y R q)
    let m := fun v => Ch*|spinSharp x R p v|
    let m' := fun v => Ch*|spinSharp y R q v|
    have hm := sharp_abs (r := (R:ℝ)) x hη (by rwa [hx]) hpm
    have hm' := sharp_abs (r := (R:ℝ)) y hη (by rwa [hy]) hqm
    obtain ⟨hF,hFB,hFd⟩ := H.companion (spinSharp x R p) hm
    obtain ⟨hG,hGB,hGd⟩ := H.companion (spinSharp y R q) hm'
    have hmB : ∑ v, m v ≤ Ch*mass := by
      simp only [m,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hm hCh
    have hmB' : ∑ v, m' v ≤ Ch*mass := by
      simp only [m',← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hm' hCh
    have hfarCov := far_companion_covariance H.transfer hCd hrate H.sigma (by linarith [H.strength])
      μ π ν hν hμ hπ o o' F G hF hG hFB hGB m m'
      (fun _ => by dsimp [m]; positivity) (fun _ => by dsimp [m']; positivity)
      hFd hGd (Ch*mass) (by dsimp [mass]; positivity) hmB hmB'
      (fun v hv => sharp_support_distance x hx p v (by
        intro hh
        change spinSharp x (R:ℝ) p v = 0 at hh
        exact hv (by simp [m,hh])))
      (fun v hv => sharp_support_distance y hy q v (by
        intro hh
        change spinSharp y (R:ℝ) q v = 0 at hh
        exact hv (by simp [m',hh]))) hfar
    have hfarCov' : |∫ V, spinContractedCovariance (π V) f h ∂μ| ≤
        D₀*(Cd*(Ch*mass)^2+2*Cd*(1+Ch*mass))*τ := by
      refine hfarCov.trans ?_
      have h := mul_le_mul hg₂ H.separated (Real.exp_nonneg _) zero_le_one
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ Cd*(Ch*mass)^2 by positivity)
      rw [mul_assoc D₀]
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ D₀ by dsimp [D₀]; positivity)
      simp only [one_mul] at h'
      calc
        _ = Cd*(Ch*mass)^2*(spinNoise (b i)^2*
            Real.exp (-rate*(R:ℝ)/(D.σ^6*5)))+2*Cd*(1+Ch*mass)*τ := by
          dsimp [τ,R]; ring
        _ ≤ Cd*(Ch*mass)^2*τ+2*Cd*(1+Ch*mass)*τ := add_le_add_left h' _
        _ = _ := by ring
    have hl := folded_leading_decay T p q o o' η η B V hη.le le_rfl hB.le hV hp hq C H.cov
    have hlt : Real.exp (-η*r) ≤ τ := (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hfar.le hη.le,
        mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) R)])).trans H.tail
    have hlead : |lead| ≤ ((n:ℝ)-1)*V*B^2*τ := by
      dsimp only [lead]
      rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) hn₁)]
      have h := hl.trans (mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ V*B^2))
      calc
        _ ≤ spinNoise (b i)^2*((n:ℝ)-1)*(V*B^2*τ) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = spinNoise (b i)^2*(((n:ℝ)-1)*(V*B^2*τ)) := by ring
        _ ≤ 1*(((n:ℝ)-1)*(V*B^2*τ)) :=
          mul_le_mul_of_nonneg_right hg₂ (by positivity)
        _ = _ := by ring
    refine (abs_sub _ _).trans ((add_le_add hfarCov' hlead).trans ?_)
    calc
      _ = far*τ := by dsimp [far]; ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) hτ (by linarith)

end SigmaModel.SpinCovarianceProof


