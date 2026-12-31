module

public import SigmaModel.Statements.Del.Laws
public import SigmaModel.Proofs.Del.RefinedLaws.Iterate
import SigmaModel.Proofs.Del.DiskChange.DeepTools
import SigmaModel.Proofs.Del.PairedReverse.Proof

/-!
# p.del.disk, Step 6: the iterated paired reverse draws (P2:L4400-4411, L4521-4530)

Target: `DelRefinedLaws.proof_of : DelPairedReverse.Stmt → DelRefinedLaws.Stmt`.

* `Geometry`: the radius recursion of P2:L4408-4411 contains the change squares of the children.
* `Levels`: the omitted laws of a level, and `p.cpt.omit` for the reverse kernel (P2:L4521-4525).
* `Step`: the costs of one paired draw.
* `Kernels`: `DelPairedReverse` on the levels of a chain.
* `Iterate`: the composition of the draws on towers of fields.

This file chooses the constants. The depth `j` draw has tolerance `η 2^(-j)/32`, so the product
of the domination constants of `k` draws is at most `(1+C_f)^k e^(η b_i/16)` once
`k G ≤ H`, where `G` bounds the change of the strength over one level.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelRefinedLaws

/-- The domination constant of `m ≤ k` steps is at most `(1+Cf)^k e^(η b_i/16)`. -/
theorem domination_le {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}
    {P : Plan r H β R hs} {D : Chain (r.schedule H β R) hs} {Cf G : ℝ} {k m : ℕ}
    (hCf : 0 ≤ Cf) (hη : 0 < P.η) (hm : m ≤ k) (hG : 0 ≤ G)
    (hkG : (k : ℝ)*G ≤ D.b P.i.val)
    (hstr : ∀ p : ℕ, D.b (P.i.val-p : ℕ) ≤ D.b P.i.val+p*G) :
    domination P D Cf m ≤ (1+Cf)^k*Real.exp (P.η*D.b P.i.val/16) := by
  have hb : 0 ≤ D.b P.i.val := le_trans (mul_nonneg (Nat.cast_nonneg _) hG) hkG
  unfold domination
  refine mul_le_mul (pow_le_pow_right₀ (by linarith) hm) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  have h1 : ∀ p ∈ Finset.range m, reverseTolerance P.η (p+1)*D.b (P.i.val-(p+1) : ℕ) ≤
      P.η*D.b P.i.val/32*(1/2)^p := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hpk : ((p+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : p+1 ≤ k)
    have h2 : D.b (P.i.val-(p+1) : ℕ) ≤ 2*D.b P.i.val := by
      have := mul_le_mul_of_nonneg_right hpk hG
      linarith [hstr (p+1)]
    have h3 : reverseTolerance P.η (p+1) = P.η/32*(1/2)^(p+1) := by
      unfold reverseTolerance
      rw [zpow_neg,zpow_natCast,one_div,inv_pow]
      ring
    have h4 : 0 ≤ reverseTolerance P.η (p+1) := by rw [h3]; positivity
    refine (mul_le_mul_of_nonneg_left h2 h4).trans_eq ?_
    rw [h3,pow_succ]
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le m) (by positivity)).trans_eq ?_
  ring

end SigmaModel.DelRefinedLaws

namespace SigmaModel

open DelRefinedLaws

/-- **p.del.disk, Step 6** (P2:L4400-4411, L4521-4530): the iterated paired reverse draws for one
pair of `Qcost`, from `DelPairedReverse`. -/
theorem DelRefinedLaws.proof_of (hPR : DelPairedReverse.Stmt) : DelRefinedLaws.Stmt := by
  intro L r hr b₁ _ a _
  obtain ⟨uMax,cMax,C₀,t₀,hu,hc,hC₀,ht₀,hker⟩ := exists_level_kernel hPR hr
  refine ⟨uMax,cMax,C₀,t₀,hu,hc,hC₀,ht₀,?_⟩
  intro u c hu0 huu hc0 hcc η hη hη1
  have hr' := hr
  obtain ⟨-,hL10,-,-,ht,
    -,-,-,-,-, -,-,-,-,-, -,-,-,-,-, -,-,-,-,-, -,-,-,-,-, -,-,-,-,-, -,-,-,-,-,
    hτ,-⟩ := hr'
  have hL : 1 ≤ L := le_trans (by norm_num) hL10
  obtain ⟨Cmin,hCmin,hrad⟩ := exists_radius hL hC₀ hη hτ ht₀ b₁
  refine ⟨Cmin,hCmin,fun C_radius hC window _ k hk => ?_⟩
  obtain ⟨b₀,-,hom⟩ := exists_omission_bind hr
  obtain ⟨G,hG,hstr⟩ := DelDiskChange.strength_step r hr
  have htol : ∀ j : ℕ, 0 < reverseTolerance η j ∧ reverseTolerance η j < 1 := fun j => by
    unfold reverseTolerance
    have h1 : (2:ℝ)^(-(j : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h0 : (0:ℝ) < 2^(-(j : ℤ)) := by positivity
    refine ⟨div_pos (mul_pos hη h0) (by norm_num),?_⟩
    have := mul_le_mul hη1.le h1 h0.le (by norm_num : (0:ℝ) ≤ 1/10)
    linarith
  have hacc : ∀ j : ℕ, 0 < reverseAccuracy L r.τzero t₀ j := fun j => by
    unfold reverseAccuracy
    have : (0:ℝ) < L := by exact_mod_cast hL
    exact lt_min ht₀ (mul_pos (pow_pos hτ 2) (zpow_pos this _))
  -- one constant for the depths `1, …, k`
  obtain ⟨Cf,Hf,hCf,-,hfam⟩ := DelPairedReverse.max_family (N := k) (fun j _ =>
    hker u c hu0 huu hc0 hcc (reverseTolerance η j) (reverseAccuracy L r.τzero t₀ j)
      (htol j).1 (htol j).2 (hacc j) (min_le_left _ _)
      (siteRadius L η C_radius b₁ (j-1)+⌈window*(L : ℝ)^(j-1)⌉₊))
  refine ⟨2^(k+1)*(1+Cf)^k,max Hf (max b₀ (max 1 (k*G))),by positivity,
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun H hH => ⟨H,le_rfl,?_⟩⟩
  simp only [max_le_iff] at hH
  obtain ⟨hHf,hHb,hH1,hHG⟩ := hH
  intro β R _ _ hs D hD hDT K hK f hf1 hf2 i hi y pair hpair j
  let _ := (r.schedule H β R).levelNeZero hs false 0
  let _ := (r.schedule H β R).levelNeZero hs false i
  have hiJ : i.val ≤ (r.schedule H β R).J := Nat.le_of_lt_succ i.isLt
  set m := min k i.val with hm
  -- the sites above `y`
  let o : SiteTower (r.schedule H β R) :=
    Fin.reverseInduction (motive := fun x => (r.schedule H β R).LevelSite false x)
      (if h : Fin.last _ = i then h ▸ y else (0,0))
      (fun l ol => if h : l.castSucc = i then h ▸ y else
        refineCorner ((r.schedule H β R).grid hs false l) ol)
  have hoi : ∀ x (h : x = i), o x = h ▸ y := by
    intro x
    induction x using Fin.reverseInduction with
    | last => intro h; simp only [o,Fin.reverseInduction_last]; exact dite_eq_left h
    | cast l _ => intro h; simp only [o,Fin.reverseInduction_castSucc]; exact dite_eq_left h
  have hoi' : o i = y := hoi i rfl
  have ho : ∀ l : Fin (r.schedule H β R).J, l.val < i.val →
      o l.castSucc = refineCorner ((r.schedule H β R).grid hs false l) (o l.succ) := by
    intro l hl
    have hne : l.castSucc ≠ i := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_castSucc] at this
      omega
    simp only [o,Fin.reverseInduction_castSucc]
    exact dite_eq_right hne
  obtain ⟨Cb,-,hCb⟩ := DelDiskChange.bounded_smooth hf2
  have hF : ∀ x, Measurable (projected K f x) := fun x =>
    (Gap.projected_bounded hK.1 hK.2.1 hf1 hCb x).1
  have hne : Nonempty (Sph 3) := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
  -- the draw of every level of the range
  have hlevel : ∀ l : Fin (r.schedule H β R).J,
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      let A := Compact.ball (o l.succ) (siteRadius L η C_radius b₁ (i.val-l.val-1))
      let W := Compact.ball (o l.succ) ⌈window*(L : ℝ)^(i.val-l.val-1)⌉₊
      let eps := reverseTolerance η (i.val-l.val)
      let acc := reverseAccuracy L r.τzero t₀ (i.val-l.val)
      ∃ S : Config ((r.schedule H β R).LevelSite false l.succ) 3 →
          Config ((r.schedule H β R).LevelSite false l.castSucc) 3,
        i.val-m ≤ l.val → l.val < i.val → Measurable S ∧
          (∃ Sstar, ((r.schedule H β R).grid hs false l).MinimumFamily r.φ (D.b l.val) r.t.τ
              (D.incoming false l) Sstar ∧ ∀ V ∈ chart r.t.τ, S V = Sstar V) ∧
          ∃ B : Config ((r.schedule H β R).grid hs false l).Y 3 → ℝ,
            (∀ E : Finset ((r.schedule H β R).LevelSite false l.succ),
              AEMeasurable B (levelOmission (D.laws false) r.t D.b l.succ E) ∧
              ∫⁻ V, ENNReal.ofReal (B V) ∂levelOmission (D.laws false) r.t D.b l.succ E ≤
                reverseBias D u c K f l (o l.succ)) ∧
            ∃ (κ : Kernel
                (Config ((r.schedule H β R).grid hs false l).Y 3 ×
                  Config ((r.schedule H β R).grid hs false l).Y 3)
                (Config ((r.schedule H β R).grid hs false l).X 3 ×
                  Config ((r.schedule H β R).grid hs false l).X 3)) (C : ℝ),
              0 ≤ C ∧ C ≤ Cf ∧
              StepKernel (g := (r.schedule H β R).grid hs false l) κ (K.steps l) r.t A W
                (reverseWidth C₀ eps acc A) acc C (Real.exp (eps*D.b l.val)) S
                (projected K f l.succ) (projected K f l.castSucc) B := by
    intro l
    let _ := (r.schedule H β R).levelNeZero hs false l.succ
    let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
    intro A W eps acc
    by_cases h : i.val-m ≤ l.val ∧ l.val < i.val
    swap
    · exact ⟨fun _ _ => Classical.choice hne,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
    obtain ⟨Cp,Hp,hCp0,hCp,hHp,hP⟩ := hfam (i.val-l.val) (by omega) (by omega)
    obtain ⟨-,hbm,S,hSm,hSs,hκ⟩ :=
      hP H β R hs (hHp.trans hHf) D hD hDT K hK f hf1 hf2 l
    have hself : o l.succ ∈ A := DelInsertion.mem_ball_of_coord (by simp) (by simp)
    obtain ⟨κ,hκ⟩ := hκ (o l.succ) A W hself (Finset.union_subset
      (DelPairedReverse.ball_mono (Nat.le_add_right _ _))
      (DelPairedReverse.ball_mono (Nat.le_add_left _ _)))
    refine ⟨S,fun _ _ => ⟨hSm,hSs,biasAt D u c K f l (o l.succ),
      fun E => ⟨hbm _ E,?_⟩,κ,Cp,hCp0.le,hCp,hκ⟩⟩
    rw [reverseBias_eq]
    exact le_iSup (fun E => ∫⁻ V, ENNReal.ofReal (biasAt D u c K f l (o l.succ) V)
      ∂levelOmission (D.laws false) r.t D.b l.succ E) E
  choose S hS using hlevel
  let P : Plan r H β R hs := ⟨i,o,b₁,η,C₀,C_radius,t₀,window,S⟩
  have hlev : ∀ l : Fin (r.schedule H β R).J, P.i.val-m ≤ l.val → l.val < P.i.val →
      LevelInput P D K (projected K f) Cf (fun l => reverseBias D u c K f l (o l.succ)) l := by
    intro l h1 h2
    obtain ⟨hSm,-,B,hB,κ,C,hC0,hCC,hκ⟩ := hS l h1 h2
    exact ⟨hSm,fun E => hom H β R hs hHb D hD hDT K hK l E,B,hB,κ,C,hC0,hCC,hκ⟩
  have hstage : ∀ n, n ≤ m → ∃ Λ, Stage P D (projected K f) Cf
      (fun l => reverseBias D u c K f l (o l.succ)) (pairCost (projected K f i) pair) n Λ := by
    intro n
    induction n with
    | zero =>
      intro _
      refine stage_zero (P := P) hr hD hF pair ?_
      change (∀ᵐ z ∂pair, agreesOff (Compact.neighbourhood {o i} b₁) z.1 z.2) ∧ _
      rw [hoi']
      exact hpair
    | succ n ih =>
      intro hn
      obtain ⟨Λ,h⟩ := ih (by omega)
      have hmi : m ≤ P.i.val := min_le_right _ _
      exact stage_succ (P := P) hr hD hCf.le hF hη ho (hrad C_radius hC) hmi (by omega) hlev h
  obtain ⟨Λ,hΛ⟩ := hstage m le_rfl
  have hj : j.val = P.i.val-m := by
    change i.val-k = i.val-m
    omega
  obtain ⟨E₁,E₂,m1,m2,hE⟩ := hΛ.marg j hj
  obtain ⟨rfl,rfl⟩ := hE (by omega)
  have hzero : levelOmission (D.laws false) r.t D.b j ∅ = (D.laws false).LevelLaw r.t D.b j := by
    unfold levelOmission; simp
  rw [hzero] at m1 m2
  -- the constants
  have hbi : H ≤ D.b i.val := hD.2.2.2.1.2.2.1 _ hiJ
  have hdom : domination P D Cf m ≤ (1+Cf)^k*Real.exp (η*D.b i.val/16) :=
    domination_le (P := P) hCf.le hη (min_le_left _ _) hG.le (hHG.trans hbi)
      (fun p => hstr H β R hs D hD p i.val hiJ)
  have hE1 : 1 ≤ Real.exp (η*D.b i.val/16) := by
    have : 0 ≤ D.b i.val := by linarith
    exact Real.one_le_exp (by positivity)
  have hk1 : (1:ℝ) ≤ (1+Cf)^k := one_le_pow₀ (by linarith)
  have hd0 : 0 ≤ domination P D Cf m := by unfold domination; positivity
  have h2d : 2^(m+1)*domination P D Cf m ≤
      2^(k+1)*(1+Cf)^k*Real.exp (η*D.b i.val/16) := by
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hdom hd0 (by positivity)
  have hdC : domination P D Cf m ≤ 2^(k+1)*(1+Cf)^k*Real.exp (η*D.b i.val/16) :=
    (le_mul_of_one_le_left hd0 (one_le_pow₀ (by norm_num))).trans h2d
  have h2m : (2:ℝ)^m ≤ 2^(k+1)*(1+Cf)^k*Real.exp (η*D.b i.val/16) := by
    have h1 : (2:ℝ)^m ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans ((le_mul_of_one_le_right (by positivity) hk1).trans
      (le_mul_of_one_le_right (by positivity) hE1))
  have hsmul : ∀ ν : Measure (Config ((r.schedule H β R).LevelSite false j) 3),
      ENNReal.ofReal (domination P D Cf m) • ν ≤
        ENNReal.ofReal (2^(k+1)*(1+Cf)^k*Real.exp (η*D.b i.val/16)) • ν := fun ν =>
    Measure.le_intro fun s _ _ => by
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hdC) _
  refine ⟨o,Λ,hoi',fun l _ h2 => ho l h2,?_,m1.trans (hsmul _),m2.trans (hsmul _),?_⟩
  · filter_upwards [hΛ.low,hΛ.core] with z hlow hcore
    refine ⟨min_le_right _ _,fun l h1 h2 => hlow l h1 h2,hcore.1,fun l h1 h2 => ?_⟩
    obtain ⟨-,⟨Sstar,hSs,hSe⟩,-⟩ := hS l h1 h2
    have hnear := hcore.2.2 l h1 h2
    refine ⟨ho l h2,hnear.1,Sstar,hSs,fun x hx => ?_⟩
    let _ := (r.schedule H β R).levelNeZero hs false l.succ
    have hguard : CutoffGuards (R := (r.schedule H β R).sideAt false l.succ) (n := 3) r.t :=
      (hD.2.2.2.2.1 false l.succ).1
    have hab := hlow l.succ (by change i.val-m ≤ l.val+1; omega)
      (by change l.val+1 ≤ i.val; omega)
    have h3 := hSe _ (DelPairedReverse.chart_of_Ecut ht hguard.2.1 hab.1)
    have h4 := hSe _ (DelPairedReverse.chart_of_Ecut ht hguard.2.1 hab.2)
    have h5 := hnear.2 x hx
    change dist (z.1 l.castSucc x) (S l (z.1 l.succ) x) ≤ _ ∧
      dist (z.2 l.castSucc x) (S l (z.2 l.succ) x) ≤ _ at h5
    rw [h3,h4] at h5
    exact h5
  · have hQ : pairCost (projected K f j) (Λ.map (fun z => (z.1 j,z.2 j))) =
        ∫⁻ z, ENNReal.ofReal (‖projected K f j (z.1 j)-projected K f j (z.2 j)‖^2) ∂Λ :=
      lintegral_map ((((hF j).comp measurable_fst).sub
        ((hF j).comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
        ((Plan.measurable_first j).prodMk (Plan.measurable_second j))
    rw [hQ,mul_add]
    refine (hΛ.cost j hj).trans (add_le_add
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h2m) _)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal h2d) (le_of_eq ?_)))
    exact Finset.sum_congr (Finset.filter_congr fun l _ => by
      change i.val-m ≤ l.val ∧ l.val < i.val ↔ i.val-k ≤ l.val ∧ l.val < i.val
      omega) fun _ _ => rfl

end SigmaModel
