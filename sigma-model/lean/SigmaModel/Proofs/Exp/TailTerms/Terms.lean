module

public import SigmaModel.Proofs.Exp.TailTerms.Packet
public import SigmaModel.Statements.Exp.Scales

/-!
# TailTerms (L1463–L1466, L1636–L1640)

Both tails are grouped by their two retained paths, with the masks bounded by one.
-/

public section

namespace SigmaModel.ExpTail

open Classical LocDerivative

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] noncomputable def inKey (e : EdgeOf G) (d : Displacements) : Finset G' :=
  pathKey X.T (X.T.blockOf X.g X.T') e d

@[expose] noncomputable def outKey (e : EdgeOf G') (d : Displacements) : Finset G' :=
  pathKey X.T' id e d

noncomputable def inCoeff (s : StepState n G G') (o : G') (P : Finset G')
    (e : EdgeOf G) (d : Displacements) : ℝ :=
  if inKey X e d = P ∧ ¬
      (placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.1))
        ≤ cutRange X.M ∧
       placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.2))
        ≤ cutRange X.M) then
    endWeight X.g X.T X.T' e o * (X.T.mask X.S.rStar X.u s.q e / 2) *
      (X.O.root (liftEdge X.T e) (atRoot (liftEdge X.T e) d.1) *
        X.O.root (liftEdge X.T e) (atRoot (liftEdge X.T e) d.2))
  else 0

noncomputable def outCoeff (s : StepState n G G') (o : G') (P : Finset G')
    (e : EdgeOf G') (d : Displacements) : ℝ :=
  if outKey X e d = P ∧ ¬
      (placeDist (X.g.coarsePlace (liftEdge X.T' e))
        (X.g.coarsePlace (atRoot (liftEdge X.T' e) d.1)) ≤ cutRange X.M ∧
       placeDist (X.g.coarsePlace (liftEdge X.T' e))
        (X.g.coarsePlace (atRoot (liftEdge X.T' e) d.2)) ≤ cutRange X.M) then
    coarseEndWeight X.T' e o *
      ((if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1) / 2) *
      (X.O.root' (liftEdge X.T' e) (atRoot (liftEdge X.T' e) d.1) *
        X.O.root' (liftEdge X.T' e) (atRoot (liftEdge X.T' e) d.2))
  else 0

private theorem mask_bound {H : Type} [AddCommGroup H] (T : Periods H)
    (R u : ℝ) (q : Config H n) (e : EdgeOf H) : 0 ≤ T.mask R u q e ∧ T.mask R u q e ≤ 1 := by
  unfold Periods.mask
  split_ifs <;> norm_num

private theorem endWeight_bound (e : EdgeOf G) (o : G') :
    0 ≤ endWeight X.g X.T X.T' e o ∧ endWeight X.g X.T X.T' e o ≤ 1 := by
  unfold endWeight
  split_ifs <;> norm_num

private theorem coarseEndWeight_bound (e : EdgeOf G') (o : G') :
    0 ≤ coarseEndWeight X.T' e o ∧ coarseEndWeight X.T' e o ≤ 1 := by
  unfold coarseEndWeight
  split_ifs <;> norm_num

private theorem factor_bound (a m : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1) :
    |a*(m/2)| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg ha.1 (div_nonneg hm.1 (by norm_num)))]
  nlinarith [mul_le_mul ha.2 hm.2 hm.1 (by norm_num : (0:ℝ) ≤ 1)]

theorem inCoeff_abs (s : StepState n G G') (o : G') (P : Finset G')
    (hg : X.g.IsLawful) {c B : ℝ} (hc : 0<c) (hB : 0 ≤ B)
    (h : X.O.IsBounded X.g c B) (e : EdgeOf G) (d : Displacements) :
    |inCoeff X s o P e d| ≤ pairAmplitude B c X.M X.g.side *
      Real.exp (-(c/4)*pairLength d) := by
  unfold inCoeff
  split_ifs with ht
  · rw [abs_mul]
    have hb := factor_bound _ _ (endWeight_bound X e o) (mask_bound X.T X.S.rStar X.u s.q e)
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans
      (omitted_coeff X.g hg X.M X.O.root hc hB h.root _ d false (by simpa using ht.2))
  · rw [abs_zero]
    unfold pairAmplitude
    positivity

theorem outCoeff_abs (s : StepState n G G') (o : G') (P : Finset G')
    (hg : X.g.IsLawful) {c B : ℝ} (hc : 0<c) (hB : 0 ≤ B)
    (h : X.O.IsBounded X.g c B) (e : EdgeOf G') (d : Displacements) :
    |outCoeff X s o P e d| ≤ pairAmplitude B c X.M X.g.side *
      Real.exp (-(c/4)*pairLength d) := by
  unfold outCoeff
  split
  · rename_i ht
    rw [abs_mul]
    have hm : 0 ≤ (if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1) ∧
        (if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1) ≤ 1 := by
      by_cases hh : hasOutput s.m
      · rw [ite_eq_left hh]
        exact mask_bound X.T' X.S.rStar X.u' s.V e
      · rw [ite_eq_right hh]
        norm_num
    have hb := factor_bound _ _ (coarseEndWeight_bound X e o) hm
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans
      (omitted_coeff X.g hg X.M X.O.root' hc hB h.root' _ d true (by simpa using ht.2))
  · rw [abs_zero]
    unfold pairAmplitude
    positivity

theorem inCoeff_key (s : StepState n G G') (o : G') (P : Finset G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (e : EdgeOf G) (d : Displacements)
    (h : inCoeff X s o P e d ≠ 0) :
    e ∈ fineRoots X.g X.T X.T' P ∧ inKey X e d = P ∧ o ∈ P := by
  unfold inCoeff at h
  split_ifs at h with hkey
  · refine ⟨(fineRoots_mem X.g X.T X.T' hg hc P e).mpr
      (hkey.1 ▸ pathKey_root X.T (X.T.blockOf X.g X.T') e d),hkey.1,?_⟩
    by_contra ho
    have h1 : X.T.blockOf X.g X.T' e.1 ≠ o :=
      fun he => ho (he ▸ (hkey.1 ▸ pathKey_root X.T (X.T.blockOf X.g X.T') e d))
    have h2 : X.T.blockOf X.g X.T' (X.T.tip e) ≠ o :=
      fun he => ho (he ▸ (hkey.1 ▸ pathKey_tip X.T (X.T.blockOf X.g X.T') e d))
    simp [endWeight,h1,h2] at h
  · exact (h rfl).elim

theorem outCoeff_key (s : StepState n G G') (o : G') (P : Finset G')
    (e : EdgeOf G') (d : Displacements) (h : outCoeff X s o P e d ≠ 0) :
    e ∈ P ×ˢ Finset.univ ∧ outKey X e d = P ∧ o ∈ P := by
  unfold outCoeff at h
  split at h
  · rename_i hkey
    have hbase : e.1 ∈ P := hkey.1 ▸ pathKey_root X.T' id e d
    have htip : X.T'.tip e ∈ P := hkey.1 ▸ pathKey_tip X.T' id e d
    refine ⟨Finset.mem_product.mpr ⟨hbase,Finset.mem_univ _⟩,hkey.1,?_⟩
    by_contra ho
    have h1 : e.1 ≠ o := fun he => ho (he ▸ hbase)
    have h2 : X.T'.tip e ≠ o := fun he => ho (he ▸ htip)
    simp [coarseEndWeight,h1,h2] at h
  · exact (h rfl).elim

theorem tailIn_eq (s : StepState n G G') (o : G') (P : Finset G') :
    X.tailIn s o P =
      ∑ e ∈ X.edges s.B, ∑' d, inCoeff X s o P e d *
        inner ℝ (X.T.diff s.q (projPair X.T e d).1) (X.T.diff s.q (projPair X.T e d).2) := by
  unfold StepOn.tailIn
  apply Finset.sum_congr rfl
  intro e _
  rw [← tsum_mul_left, ← (displacementEquiv (liftEdge X.T e)).tsum_eq]
  apply tsum_congr
  intro d
  rw [pair_at_eq]
  let guard : Prop := inKey X e d = P ∧ ¬
    (placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.1))
      ≤ cutRange X.M ∧
     placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.2))
      ≤ cutRange X.M)
  have hkey : blocksOf X.g X.T X.T'
      ((bondPathSites (liftEdge X.T e) (atRoot (liftEdge X.T e) d.1) ∪
        bondPathSites (liftEdge X.T e) (atRoot (liftEdge X.T e) d.2)).image X.T.proj) =
      inKey X e d := by
    simp only [inKey,pathKey,pairPath,blocksOf,Finset.image_image]
  by_cases h : guard
  · have h' : inKey X e d = P ∧ ¬
        (placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.1))
          ≤ cutRange X.M ∧
         placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.2))
          ≤ cutRange X.M) := h
    unfold inCoeff
    rw [ite_eq_left h']
    unfold StepOn.tailInSummand
    have hleft := h'
    rw [← hkey] at hleft
    simp only [pairAt,liftEdge,projPair] at hleft ⊢
    erw [ite_eq_left hleft]
    ring
  · have h' : ¬ (inKey X e d = P ∧ ¬
        (placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.1))
          ≤ cutRange X.M ∧
         placeDist (edgePlace (liftEdge X.T e)) (edgePlace (atRoot (liftEdge X.T e) d.2))
          ≤ cutRange X.M)) := h
    unfold inCoeff
    rw [ite_eq_right h']
    unfold StepOn.tailInSummand
    have hleft := h'
    rw [← hkey] at hleft
    simp only [pairAt,liftEdge,projPair] at hleft ⊢
    erw [ite_eq_right hleft]
    ring

theorem tailOut_eq (s : StepState n G G') (o : G') (P : Finset G') :
    X.tailOut s o P =
      ∑ e ∈ X.T'.bondsIn s.B, ∑' d, outCoeff X s o P e d *
        inner ℝ (X.T'.diff s.V (projPair X.T' e d).1)
          (X.T'.diff s.V (projPair X.T' e d).2) := by
  unfold StepOn.tailOut
  apply Finset.sum_congr rfl
  intro e _
  rw [← tsum_mul_left, ← (displacementEquiv (liftEdge X.T' e)).tsum_eq]
  apply tsum_congr
  intro d
  rw [pair_at_eq]
  simp only [outCoeff,StepOn.tailOutSummand,outKey,pathKey,pairPath,Function.id_comp,
    pairAt,liftEdge,projPair]
  split_ifs <;> simp_all <;> ring

@[expose] noncomputable def inBudget (a : Displacements → ℝ) (o : G') (P : Finset G') : ℝ :=
  pairBudget (fineRoots X.g X.T X.T') (inKey X) a o P

@[expose] noncomputable def outBudget (a : Displacements → ℝ) (o : G') (P : Finset G') : ℝ :=
  pairBudget (fun P => P ×ˢ Finset.univ) (outKey X) a o P

theorem kind_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (r : ℕ)
    (hr : r ≤ 8) (hb : 0 ≤ X.b) (hu : 0 ≤ X.u') (hu' : 8*X.u' ≤ 1)
    (a : Displacements → ℝ) (ha : ∀ d, 0 ≤ a d) (hs : Summable a)
    (hIn : ∀ s o P e d, |inCoeff X s o P e d| ≤ a d)
    (hOut : ∀ s o P e d, |outCoeff X s o P e d| ≤ a d) :
    X.KindBound r .tail (fun o P => 4096*X.b*(inBudget X a o P+outBudget X a o P)) := by
  have hi (o : G') (P : Finset G') : 0 ≤ inBudget X a o P :=
    pairBudget_nonneg _ _ _ ha _ _
  have ho (o : G') (P : Finset G') : 0 ≤ outBudget X a o P :=
    pairBudget_nonneg _ _ _ ha _ _
  have hsumIn (s : StepState n G G') (o : G') (P : Finset G') :=
    budget_series_abs (fineRoots X.g X.T X.T') (inKey X) a ha hs o P (X.edges s.B)
      (inCoeff X s o P) (hIn s o P) (inCoeff_key X s o P hg hc)
  have hsumOut (s : StepState n G G') (o : G') (P : Finset G') :=
    budget_series_abs (fun P => P ×ˢ Finset.univ) (outKey X) a ha hs o P (X.T'.bondsIn s.B)
      (outCoeff X s o P) (hOut s o P) (outCoeff_key X s o P)
  have hin (s : StepState n G G') (o : G') (P : Finset G') :
      |X.tailIn s o P| ≤ 4*inBudget X a o P := by
    rw [tailIn_eq]
    exact (series_value X.T s.q a ha hs _ _ (hIn s o P) (projPair X.T)).trans
      (mul_le_mul_of_nonneg_left (hsumIn s o P) (by norm_num))
  have hout (s : StepState n G G') (o : G') (P : Finset G') :
      |X.tailOut s o P| ≤ 4*outBudget X a o P := by
    rw [tailOut_eq]
    exact (series_value X.T' s.V a ha hs _ _ (hOut s o P) (projPair X.T')).trans
      (mul_le_mul_of_nonneg_left (hsumOut s o P) (by norm_num))
  refine ⟨fun o P => mul_nonneg (mul_nonneg (by norm_num) hb) (add_nonneg (hi o P) (ho o P)),
    ?_, ?_, ?_⟩
  · intro o P hn
    have hmem : o ∈ P := by
      by_contra hh
      apply hn
      rw [inBudget,outBudget,pairBudget_zero _ _ _ _ _ (Or.inl hh),
        pairBudget_zero _ _ _ _ _ (Or.inl hh),add_zero,mul_zero]
    have hconn : X.T'.Connected P := by
      by_contra hh
      have h₁ (e : EdgeOf G) (d : Displacements) : inKey X e d ≠ P :=
        fun he => hh (he ▸ fine_pathKey_conn X.g X.T X.T' hg hc e d)
      have h₂ (e : EdgeOf G') (d : Displacements) : outKey X e d ≠ P :=
        fun he => hh (he ▸ coarse_pathKey_conn X.T' e d)
      apply hn
      rw [inBudget,outBudget,pairBudget_zero _ _ _ _ _ (Or.inr h₁),
        pairBudget_zero _ _ _ _ _ (Or.inr h₂),add_zero,mul_zero]
    simp [StepOn.supp,StepLabel.IsMark,StepOn.place]
    rw [Finset.insert_eq_of_mem hmem]
    exact wide_connected X.T' X.g X.M P hconn
  · intro s o P _ _ _
    change ‖((X.b * (X.tailOut s o P - X.tailIn s o P) : ℝ) : 𝕜)‖ ≤ _
    rw [RCLike.norm_ofReal, abs_mul, abs_of_nonneg hb]
    have hh₀ : |X.tailOut s o P-X.tailIn s o P| ≤
        |X.tailOut s o P|+|X.tailIn s o P| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (X.tailOut s o P) (X.tailIn s o P)
    have hh := hh₀.trans (add_le_add (hout s o P) (hin s o P))
    have hh' := mul_le_mul_of_nonneg_left hh hb
    nlinarith [mul_nonneg hb (hi o P),mul_nonneg hb (ho o P)]
  · intro s o P _ _ _ hno
    let C := outCoeff X s o P
    let K := (X.T'.bondsIn P) ×ˢ (X.T'.bondsIn P)
    have hk (e : EdgeOf G') (_ : e ∈ X.T'.bondsIn s.B) (d : Displacements)
        (hd : projPair X.T' e d ∉ K) : C e d = 0 := by
      by_contra! h
      have he := (outCoeff_key X s o P e d h).2.1
      apply hd
      change projPair X.T' e d ∈ (X.T'.bondsIn P) ×ˢ (X.T'.bondsIn P)
      rw [← he]
      exact projPair_mem X.T' e d
    have hj := innerSeries_jet X.T' a ha hs (X.T'.bondsIn s.B) C (hOut s o P)
      (projPair X.T') K hk s.V hu hu' hr
    let f (V : Config G' n) := ∑ e ∈ X.T'.bondsIn s.B, ∑' d, C e d *
      inner ℝ (X.T'.diff V (projPair X.T' e d).1) (X.T'.diff V (projPair X.T' e d).2)
    have he (V : Config G' n) : X.expo {s with V := V} .tail o P =
        ((X.b*(f V - X.tailIn s o P) : ℝ) : 𝕜) := by
      have hOutEq : X.tailOut {s with V := V} o P = f V := by
        rw [tailOut_eq]
        apply Finset.sum_congr rfl
        intro e _
        apply tsum_congr
        intro d
        simp [C,outCoeff,hno]
      change ((X.b * (X.tailOut {s with V := V} o P - X.tailIn s o P) : ℝ) : 𝕜) = _
      rw [hOutEq]
    let L : ℝ →L[ℝ] 𝕜 := X.b • RCLike.ofRealCLM
    have hLapply (r : ℝ) : L r = ((X.b*r : ℝ) : 𝕜) := by
      simp [L,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_mul]
    simp_rw [he, ← hLapply]
    have hL : ‖L‖ ≤ X.b := by
      apply ContinuousLinearMap.opNorm_le_bound _ hb
      intro z
      rw [hLapply,RCLike.norm_ofReal,abs_mul,abs_of_nonneg hb, ← Real.norm_eq_abs]
    constructor
    · intro m A
      exact L.contDiff.contDiffAt.comp 0 ((hj.1 m A).sub contDiffAt_const)
    · intro m hm A hA
      have hjs := hj.2 m hm A hA
      have hcont := (hj.1 m A).of_le (show (m : WithTop ℕ∞) ≤ r by exact_mod_cast hm)
      change ‖iteratedFDeriv ℝ m (L ∘ (fun z => f (rotateSpins A z s.V) -
        X.tailIn s o P)) 0 (fun j => Pi.single j 1)‖ ≤ _
      rw [L.iteratedFDeriv_comp_left (hcont.sub contDiffAt_const) le_rfl]
      have hn := L.le_opNorm (iteratedFDeriv ℝ m
        (fun z => f (rotateSpins A z s.V)-X.tailIn s o P) 0 (fun j => Pi.single j 1))
      refine hn.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) |>.trans ?_
      have hconst : ‖iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => X.tailIn s o P) 0
          (fun j => Pi.single j 1)‖ ≤ |X.tailIn s o P| := by
        cases m with
        | zero => simp
        | succ m => simp [iteratedFDeriv_succ_const]
      have hh : ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z s.V) -
          X.tailIn s o P) 0 (fun j => Pi.single j 1)‖ ≤
          4096*(inBudget X a o P+outBudget X a o P) := by
        rw [show (fun z => f (rotateSpins A z s.V) - X.tailIn s o P) =
          (fun z => f (rotateSpins A z s.V)) - fun _ => X.tailIn s o P from rfl,
          iteratedFDeriv_sub_apply hcont contDiffAt_const, sub_apply]
        have hh := (norm_sub_le _ _).trans (add_le_add hjs hconst)
        have ht := hin s o P
        have hs : (∑ e ∈ X.T'.bondsIn s.B, ∑' d, |C e d|) ≤ outBudget X a o P :=
          hsumOut s o P
        exact hh.trans (by linarith [hi o P,ho o P])
      exact (mul_le_mul_of_nonneg_left hh hb).trans_eq (by ring)

end SigmaModel.ExpTail
