module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.Misc.PI1
public import YMFlow.Lib.Ward.PK2

/-!
# YMFlow.Lib.Ward.RL1

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Joint.Clause2`
- `YMFlow.M3.Proofs.Joint.GapB`
- `YMFlow.M3.Proofs.Joint.GapH`
- `YMFlow.M3.Proofs.Joint.GapK`
- `YMFlow.M3.Proofs.Joint.GapP`
- `YMFlow.M3.Proofs.Joint.HessFF`
- `YMFlow.M3.Proofs.Joint.Mfd`
- `YMFlow.M3.Proofs.Joint.Q`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- l.image (i) near `t = 0`: `q_f(U^{(t/b²)}) = U^{(t)}_f`. -/
theorem eventually_hq (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (f : Link ℤ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), K.q f.2 (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) = magField X t f := by
  obtain ⟨t₀, ht₀, h⟩ := YMFlow.Lib.Torus.part_one K
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) ht₀] with t ht
  have e1 : magField (fineX K.b X) t = magField X (t / (K.b : ℝ) ^ 2) := by
    rw [fineX, YMFlow.Lib.Laplace.magField_smul, inv_mul_eq_div]
  rw [e1]
  exact h X hX t (by simpa [Real.dist_eq] using ht) f.1 f.2

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

theorem summable_fst (f : Pt ℤ → ℝ) (hf : Summable f) : Summable fun e : Link ℤ => f e.1 := by
  have h := Summable.mul_of_nonneg (f := fun x => |f x|) (g := fun _ : Dir => (1 : ℝ)) hf.abs
    (Summable.of_finite) (fun _ => abs_nonneg _) (fun _ => zero_le_one)
  refine Summable.of_norm_bounded h fun e => ?_
  simp [Real.norm_eq_abs]

theorem summable_tgt (f : Pt ℤ → ℝ) (hf : Summable f) : Summable fun e : Link ℤ => f e.tgt := by
  have hi : ∀ i : Dir, Summable fun x : Pt ℤ => |f (x + unit i)| := fun i =>
    hf.abs.comp_injective (add_left_injective (unit i))
  have h : Summable fun p : Pt ℤ × Dir => |f (p.1 + unit p.2)| := by
    refine (summable_prod_of_nonneg (f := fun p : Pt ℤ × Dir => |f (p.1 + unit p.2)|)
      fun p => abs_nonneg _).2 ⟨fun x => Summable.of_finite, ?_⟩
    refine (summable_sum (s := Finset.univ) fun i _ => hi i).congr fun x => ?_
    rw [tsum_fintype]
  exact Summable.of_norm_bounded h fun e => le_of_eq (Real.norm_eq_abs _)

theorem pdist_le_enorm4 (x z : Pt ℤ) : (pdist x z : ℝ) ≤ enorm4 (ptR x - ptR z) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => CoordAbs.cabs (x i - z i))
  unfold pdist
  rw [hi]
  refine le_trans (le_of_eq ?_) (YMFlow.Lib.Misc.abs_le_enorm4 (ptR x - ptR z) i)
  show ((x i - z i).natAbs : ℝ) = _
  rw [Nat.cast_natAbs]
  simp [ptR]

/-- **`|S∘(x,z)| ≤ Ce^{-c|x-z|}`** at `t⁰`. -/
theorem So0_bound (b : ℕ) (hb : 0 < b) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (hS : So.ExpDecay X (finePtSites b) (finePtSites b)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x z, mx (So 0 x z) ≤ C * Real.exp (-(c * pdist x z)) := by
  obtain ⟨C, c, hc, h⟩ := hS
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨(Fintype.card (LieIdx N) : ℝ) * Fintype.card (LieIdx N) * max C 0, c / b,
    by positivity, by positivity, fun x z => ?_⟩
  have hent : ∀ α β, |So 0 x z α β| ≤ max C 0 * Real.exp (-(c / b * pdist x z)) := fun α β => by
    have h1 := h 0 x z α β
    rw [Fin.val_zero, taylorCoeff_zero_eq] at h1
    have hfr : So.frame X (finePtSites b) (finePtSites b) 0 x z α β = So 0 x z α β := by
      simp [TKer.frame, YMFlow.Lib.Misc.Upsilon_zero, TKer.eval, Fin.sum_univ_three]
    rw [hfr] at h1
    refine h1.trans (le_trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le) ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _)
    have hpos : (finePtSites b).pos x - (finePtSites b).pos z = (b : ℝ)⁻¹ • (ptR x - ptR z) := by
      simp [finePtSites, smul_sub]
    rw [hpos, YMFlow.Lib.Misc.enorm4_smul (by positivity)]
    have := pdist_le_enorm4 x z
    rw [div_mul_eq_mul_div, neg_le_neg_iff, div_le_iff₀ hb']
    have h2 : c * (pdist x z : ℝ) ≤ c * enorm4 (ptR x - ptR z) := mul_le_mul_of_nonneg_left this hc.le
    calc c * (pdist x z : ℝ) ≤ c * enorm4 (ptR x - ptR z) := h2
      _ = c * ((b : ℝ)⁻¹ * enorm4 (ptR x - ptR z)) * b := by field_simp
  unfold mx
  calc ∑ α, ∑ β, |So 0 x z α β| ≤ ∑ _α : LieIdx N, ∑ _β : LieIdx N, max C 0 * Real.exp (-(c / b * pdist x z)) :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hent α β
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem summable_exp_pdist {c : ℝ} (hc : 0 < c) (z : Pt ℤ) :
    Summable fun x : Pt ℤ => Real.exp (-(c * pdist x z)) := by
  have h := (Equiv.subRight z).summable_iff.2 (YMFlow.Lib.Series.summable_exp_pt hc)
  refine h.congr fun x => ?_
  simp [YMFlow.Lib.Critical.pdist_sub_zero x z]

theorem summable_norm_fin (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0) :
    Summable fun e => ‖A e‖ :=
  summable_of_ne_finset_zero (s := s) fun e he => by rw [hA e he, norm_zero]

theorem transField_at_zero (Y : Lie N) (B : Field ℤ (Lie N)) : transField Y 0 B = expField B := by
  funext e
  simp [transField, YMFlow.Lib.Misc.Upsilon_zero, YMFlow.Lib.SUChart.matAct_one,
    YMFlow.Lib.Laplace.magField_zero, expField]

theorem expField_zero_Z : expField (0 : Field ℤ (Lie N)) = 1 := by
  funext e
  simp [expField, YMFlow.Lib.SUChart.expSU_zero']

theorem norm_sq_basis (Y : Lie N) : ‖Y‖ ^ 2 = ∑ α, inner ℝ (lieBasis N α) Y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (lieBasis N).sum_inner_mul_inner Y Y]
  exact Finset.sum_congr rfl fun α _ => by rw [real_inner_comm, sq]

theorem inner_matAct_basis (Y Z : Lie N) (M : LieEnd N) :
    inner ℝ Y (matAct M Z) = ∑ α, ∑ β, inner ℝ (lieBasis N α) Y * M α β * inner ℝ (lieBasis N β) Z := by
  rw [← (lieBasis N).sum_inner_mul_inner Y (matAct M Z)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [YMFlow.Lib.Misc.inner_matAct, Finset.mul_sum, real_inner_comm]
  exact Finset.sum_congr rfl fun β _ => by ring

open scoped Classical in
/-- Sums over the free labels of a function which vanishes off `s` and on the tree. -/
theorem sum_free {b : ℕ} (s : Finset (Link ℤ)) (F : Link ℤ × LieIdx N → ℝ)
    (hF : ∀ q, F q ≠ 0 → ¬ inTree b q.1) :
    ∑ p ∈ (s ×ˢ Finset.univ).subtype (fun q : Link ℤ × LieIdx N => ¬ inTree b q.1), F p.1 =
      ∑ e ∈ s, ∑ α, F (e, α) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := F), Finset.sum_filter_of_ne fun q _ hq => hF q hq,
    Finset.sum_product]

/-- **`HessGe` for Lie-valued fields** of finite support which vanish on the tree. -/
theorem hessGe_lie {b : ℕ} (H : FreeLinkZ b N → FreeLinkZ b N → ℝ) (c₀ : ℝ) (hH : M2.HessGe H c₀)
    (Kk : Link ℤ → Link ℤ → LieEnd N) (hK : ∀ p p', H p p' = Kk p.1.1 p'.1.1 p.1.2 p'.1.2)
    (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0) (hT : ∀ e, inTree b e → A e = 0) :
    c₀ * ∑ e ∈ s, ‖A e‖ ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, inner ℝ (A e) (matAct (Kk e e') (A e')) := by
  classical
  set f : Link ℤ × LieIdx N → ℝ := fun q => inner ℝ (lieBasis N q.2) (A q.1)
  have hf : ∀ q, f q ≠ 0 → ¬ inTree b q.1 := fun q hq ht => hq (by simp [f, hT q.1 ht])
  have hfs : ∀ q, f q ≠ 0 → q.1 ∈ s := fun q hq => by
    by_contra h
    exact hq (by simp [f, hA q.1 h])
  set T := (s ×ˢ Finset.univ).subtype (fun q : Link ℤ × LieIdx N => ¬ inTree b q.1)
  have hT' : ∀ p : FreeLinkZ b N, f p.1 ≠ 0 → p ∈ T := fun p hp => by
    rw [Finset.mem_subtype, Finset.mem_product]
    exact ⟨hfs _ hp, Finset.mem_univ _⟩
  set a : FreeLinkZ b N →₀ ℝ := Finsupp.onFinset T (fun p => f p.1) hT'
  have h := hH a
  have hL : a.sum (fun _ x => x ^ 2) = ∑ e ∈ s, ‖A e‖ ^ 2 := by
    rw [Finsupp.onFinset_sum _ fun _ => by ring]
    rw [sum_free s (fun q => f q ^ 2) fun q hq => hf q fun h0 => hq (by rw [h0]; ring)]
    exact Finset.sum_congr rfl fun e _ => (norm_sq_basis (A e)).symm
  have hR : (a.sum fun p x => a.sum fun p' y => x * H p p' * y) =
      ∑ e ∈ s, ∑ e' ∈ s, inner ℝ (A e) (matAct (Kk e e') (A e')) := by
    have h0 : ∀ p, (a.sum fun p' y => (0 : ℝ) * H p p' * y) = 0 := fun p => by simp
    rw [Finsupp.onFinset_sum _ h0]
    have h1 : ∀ p : FreeLinkZ b N, (a.sum fun p' y => f p.1 * H p p' * y) =
        ∑ e' ∈ s, ∑ β, f p.1 * Kk p.1.1 e' p.1.2 β * f (e', β) := fun p => by
      rw [Finsupp.onFinset_sum _ fun _ => by ring]
      simp only [hK]
      exact sum_free s (fun q => f p.1 * Kk p.1.1 q.1 p.1.2 q.2 * f q) fun q hq =>
        hf q fun h0 => hq (by rw [h0, mul_zero])
    simp only [h1]
    rw [sum_free s (fun q => ∑ e' ∈ s, ∑ β, f q * Kk q.1 e' q.2 β * f (e', β)) fun q hq =>
      hf q fun h0 => hq (by simp [h0])]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [inner_matAct_basis]
  rw [hL, hR] at h
  exact h

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

theorem mul_zero_apply {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s : S) (s'' : S'') :
    (F.mul G) 0 s s'' = ∑' s', F 0 s s' * G 0 s' s'' := by
  simp [TKer.mul, Fin.sum_univ_three]

theorem tcM_zero_eval (F : ℝ → LieEnd N) : tcM 0 F = F 0 := by
  ext α β
  simp [tcM, taylorCoeff_zero_eq]

theorem zero_matAct (Y : Lie N) : matAct (0 : LieEnd N) Y = 0 := by
  simp [matAct]

theorem mx_neg (M : LieEnd N) : mx (-M) = mx M := by
  simp [mx]

theorem mx_sub_le (M M' : LieEnd N) : mx (M - M') ≤ mx M + mx M' := by
  rw [sub_eq_add_neg]
  exact (mx_add_le _ _).trans (by rw [mx_neg])

theorem Kker_zero {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    Kker W X 0 e e' = Kt W X 0 e e' := by
  rw [Kker_eq W hX 0 e e']
  exact tcM_zero_eval _

theorem Kker_zero_symm {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1)
    (e e' : Link ℤ) : Kker W X 0 e' e = (Kker W X 0 e e').transpose := by
  rw [Kker_zero W hX, Kker_zero W hX, YMFlow.Lib.Critical.Kt_symm]

theorem mx_Kker_zero_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1)
    (e e' : Link ℤ) :
    mx (Kker W X 0 e e') ≤ dom W e e' + mx ((DDt X 0 e e').transpose) := by
  rw [Kker_zero_symm W hX, YMFlow.Lib.Critical.mx_transpose, Kker_zero W hX, YMFlow.Lib.Critical.Kt_eq,
    mul_zero, YMFlow.Lib.SUChart.Ex_zero, Matrix.mul_one]
  refine (mx_sub_le _ _).trans ?_
  gcongr
  rw [YMFlow.Lib.Critical.mx_transpose]
  have h := mx_tcM_Phi_le W hX e e' (j := 0) (by norm_num)
  rwa [tcM_zero_eval] at h

theorem summable_mx_Kker_zero {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1)
    (e : Link ℤ) : Summable fun e' => mx (Kker W X 0 e e') := by
  have hd : Summable fun e' => dom W e e' := by
    simpa using summable_dom_weight W e 0
  have hD : Summable fun e' => mx ((DDt X 0 e e').transpose) :=
    summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL e.1 ∪ YMFlow.Lib.Misc.sL e.tgt) fun e' he' => by
      rw [YMFlow.Lib.Critical.DDt_zero X 0 he', Matrix.transpose_zero, mx_zero]
  exact (hd.add hD).of_nonneg_of_le (fun _ => mx_nonneg _) (mx_Kker_zero_le W hX e)

theorem QQ_zero_symm (K : Construction N ε) (X : Lie N) (e e' : Link ℤ) :
    ((QprimeKer K X).adj.mul (QprimeKer K X)) 0 e' e =
      (((QprimeKer K X).adj.mul (QprimeKer K X)) 0 e e').transpose := by
  rw [mul_zero_apply, mul_zero_apply, Matrix.transpose_tsum]
  refine tsum_congr fun f => ?_
  simp only [TKer.adj, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem Dker0_zero (X : Lie N) (e : Link ℤ) (x : Pt ℤ) :
    Dker0 X 0 e x = (if x = e.tgt then 1 else 0) - (if x = e.1 then 1 else 0) := by
  rw [Dker0_eq]
  show tcM 0 _ = _
  rw [tcM_zero_eval]
  simp [Dm, YMFlow.Lib.SUChart.Ex_zero]

theorem norm_matAct_le (M : LieEnd N) (Y : Lie N) : ‖matAct M Y‖ ≤ mx M * ‖Y‖ := by
  unfold matAct mx
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [norm_smul, (lieBasis N).orthonormal.1 α, mul_one, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 β, one_mul]

theorem matAct_sum_left {ι : Type*} (s : Finset ι) (M : ι → LieEnd N) (Y : Lie N) :
    matAct (∑ i ∈ s, M i) Y = ∑ i ∈ s, matAct (M i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_matAct]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, YMFlow.Lib.SUChart.matAct_add_left, ih]

theorem matAct_sub_left (M M' : LieEnd N) (Y : Lie N) : matAct (M - M') Y = matAct M Y - matAct M' Y := by
  rw [sub_eq_add_neg, YMFlow.Lib.SUChart.matAct_add_left, sub_eq_add_neg]
  congr 1
  simp [matAct, Finset.sum_neg_distrib, neg_mul]

theorem matAct_neg_left (M : LieEnd N) (Y : Lie N) : matAct (-M) Y = -matAct M Y := by
  have h := matAct_sub_left 0 M Y
  rwa [zero_sub, zero_matAct, zero_sub] at h

theorem mx_one_nonneg : 0 ≤ mx (1 : LieEnd N) := mx_nonneg _

open scoped Classical in
theorem fineD_zero (b : ℕ) (X : Lie N) (e : Link ℤ) (x : Pt ℤ) :
    fineD b X 0 e x = if InCoarseZ b x then 0 else Dker0 (fineX b X) 0 e x := by
  unfold fineD
  rfl

theorem fineD_zero_eq_zero (b : ℕ) (X : Lie N) (e : Link ℤ) (x : Pt ℤ)
    (hx : x ∉ ({e.1, e.tgt} : Finset (Pt ℤ))) : fineD b X 0 e x = 0 := by
  classical
  rw [fineD_zero, Dker0_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [hx.1, hx.2]

theorem mx_fineD_zero_le (b : ℕ) (X : Lie N) (e : Link ℤ) (x : Pt ℤ) :
    mx (fineD b X 0 e x) ≤ mx (1 : LieEnd N) := by
  classical
  rw [fineD_zero, Dker0_zero]
  have hne := YMFlow.Lib.Torus.tgt_ne e
  split_ifs <;> simp_all [mx_zero, mx_neg, mx_nonneg]

theorem matAct_fineD_zero (b : ℕ) (X : Lie N) (e : Link ℤ) (x : Pt ℤ) (χ : Pt ℤ → Lie N)
    (hχ : ∀ x, InCoarseZ b x → χ x = 0) :
    matAct (fineD b X 0 e x) (χ x) = matAct (Dker0 (fineX b X) 0 e x) (χ x) := by
  classical
  rw [fineD_zero]
  split_ifs with h
  · rw [hχ x h, YMFlow.Lib.Misc.matAct_zero, YMFlow.Lib.Misc.matAct_zero]
  · rfl

/-- `𝒟∘` at `t⁰` on an internal function is the gradient. -/
theorem tsum_fineD_zero (b : ℕ) (X : Lie N) (e : Link ℤ) (χ : Pt ℤ → Lie N)
    (hχ : ∀ x, InCoarseZ b x → χ x = 0) :
    ∑' x, matAct (fineD b X 0 e x) (χ x) = χ e.tgt - χ e.1 := by
  have hne := YMFlow.Lib.Torus.tgt_ne e
  rw [tsum_eq_sum (s := ({e.1, e.tgt} : Finset (Pt ℤ))) fun x hx => by
    rw [fineD_zero_eq_zero b X e x hx, zero_matAct]]
  have ht : Dker0 (fineX b X) 0 e e.tgt = 1 := by rw [Dker0_zero]; simp [hne]
  have hs : Dker0 (fineX b X) 0 e e.1 = -1 := by rw [Dker0_zero]; simp [hne.symm]
  rw [Finset.sum_pair hne.symm, matAct_fineD_zero b X e _ χ hχ, matAct_fineD_zero b X e _ χ hχ, ht, hs,
    matAct_neg_left, YMFlow.Lib.SUChart.matAct_one, YMFlow.Lib.SUChart.matAct_one]
  abel

theorem matAct_finset_sum {ι : Type*} (s : Finset ι) (M : LieEnd N) (Y : ι → Lie N) :
    matAct M (∑ i ∈ s, Y i) = ∑ i ∈ s, matAct M (Y i) :=
  map_sum (YMFlow.Lib.SUChart.matActLin M) Y s

theorem apply_fin {S S' : Type} (F : TKer N S S') (f : S' → Lie N) (s : S) (U : Finset S')
    (hU : ∀ s' ∉ U, matAct (F 0 s s') (f s') = 0) : F.apply 0 f s = ∑ s' ∈ U, matAct (F 0 s s') (f s') :=
  tsum_eq_sum hU

/-- `(FG)f = F(Gf)` at `t⁰` when all sums are finite. -/
theorem apply_mul_of {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (f : S'' → Lie N) (s : S)
    (T : Finset S') (U : Finset S'')
    (ha : ∀ s'' ∉ U, matAct ((F.mul G) 0 s s'') (f s'') = 0)
    (hb : ∀ s'' ∈ U, ∀ s' ∉ T, F 0 s s' * G 0 s' s'' = 0)
    (hc : ∀ s' ∉ T, matAct (F 0 s s') (G.apply 0 f s') = 0)
    (hd : ∀ s' ∈ T, ∀ s'' ∉ U, matAct (G 0 s' s'') (f s'') = 0) :
    (F.mul G).apply 0 f s = F.apply 0 (G.apply 0 f) s := by
  rw [apply_fin _ _ _ U ha, apply_fin _ _ _ T hc]
  have e1 : ∀ s'' ∈ U, matAct ((F.mul G) 0 s s'') (f s'') =
      ∑ s' ∈ T, matAct (F 0 s s') (matAct (G 0 s' s'') (f s'')) := fun s'' hs'' => by
    rw [mul_zero_apply, tsum_eq_sum (s := T) fun s' hs' => hb s'' hs'' s' hs', matAct_sum_left]
    exact Finset.sum_congr rfl fun s' _ => YMFlow.Lib.SUChart.matAct_mul _ _ _
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' hs' => ?_
  rw [apply_fin _ _ _ U (hd s' hs'), matAct_finset_sum]

theorem apply_sub {S S' : Type} (F G : TKer N S S') (f : S' → Lie N) (s : S) (U : Finset S')
    (hf : ∀ s' ∉ U, f s' = 0) : (F - G).apply 0 f s = F.apply 0 f s - G.apply 0 f s := by
  have h0 : ∀ (H : TKer N S S'), ∀ s' ∉ U, matAct (H 0 s s') (f s') = 0 := fun H s' hs' => by
    rw [hf s' hs', YMFlow.Lib.Misc.matAct_zero]
  rw [apply_fin _ _ _ U (h0 _), apply_fin _ _ _ U (h0 _), apply_fin _ _ _ U (h0 _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, matAct_sub_left]

theorem one_apply {S : Type} [DecidableEq S] (f : S → Lie N) (s : S) : (TKer.one : TKer N S S).apply 0 f s = f s := by
  rw [apply_fin _ _ _ {s} fun s' hs' => by
    rw [Finset.mem_singleton] at hs'
    simp [TKer.one, Ne.symm hs', zero_matAct]]
  simp [TKer.one, YMFlow.Lib.SUChart.matAct_one]

/-- The endpoints of the links of a finite set. -/
def ends (s : Finset (Link ℤ)) : Finset (Pt ℤ) := s.biUnion fun e => {e.1, e.tgt}

theorem mem_ends {s : Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ s) : e.1 ∈ ends s ∧ e.tgt ∈ ends s :=
  ⟨Finset.mem_biUnion.2 ⟨e, he, by simp⟩, Finset.mem_biUnion.2 ⟨e, he, by simp⟩⟩

theorem fineD_zero_eq_zero' (b : ℕ) (X : Lie N) (s : Finset (Link ℤ)) (e : Link ℤ) (he : e ∈ s) (x : Pt ℤ)
    (hx : x ∉ ends s) : fineD b X 0 e x = 0 :=
  fineD_zero_eq_zero b X e x fun h => hx (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact (mem_ends he).1
    · exact (mem_ends he).2)

/-- `g = 𝒟∘*A` at `t⁰`. -/
def gA (b : ℕ) (X : Lie N) (A : Link ℤ → Lie N) : Pt ℤ → Lie N := (fineD b X).adj.apply 0 A

/-- `φ = S∘𝒟∘*A` at `t⁰`. -/
def phiA (b : ℕ) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ)) (A : Link ℤ → Lie N) : Pt ℤ → Lie N :=
  So.apply 0 (gA b X A)

theorem gA_eq_zero (b : ℕ) (X : Lie N) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0)
    (z : Pt ℤ) (hz : z ∉ ends s) : gA b X A z = 0 := by
  unfold gA TKer.apply
  refine (tsum_congr fun e => ?_).trans tsum_zero
  by_cases he : e ∈ s
  · simp [TKer.adj, fineD_zero_eq_zero' b X s e he z hz, zero_matAct]
  · rw [hA e he, YMFlow.Lib.Misc.matAct_zero]

theorem phiA_eq (b : ℕ) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ)) (A : Link ℤ → Lie N) (s : Finset (Link ℤ))
    (hA : ∀ e ∉ s, A e = 0) (x : Pt ℤ) :
    phiA b X So A x = ∑ z ∈ ends s, matAct (So 0 x z) (gA b X A z) :=
  apply_fin _ _ _ _ fun z hz => by rw [gA_eq_zero b X A s hA z hz, YMFlow.Lib.Misc.matAct_zero]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- `φ = S∘𝒟∘*A` is summable for `A` of finite support. -/
theorem phiA_summable {ε : ℝ} (K : Construction N ε) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (hS : IsGappedLapInv K X So) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0) :
    Summable fun x => ‖phiA K.b X So A x‖ := by
  obtain ⟨C, c, hC, hc, h⟩ := So0_bound K.b K.b_pos X So hS.2.1
  have hsum : Summable fun x => ∑ z ∈ ends s, C * Real.exp (-(c * pdist x z)) * ‖gA K.b X A z‖ :=
    summable_sum fun z _ => ((summable_exp_pdist hc z).mul_left C).mul_right _
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
  rw [phiA_eq K.b X So A s hA x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  exact (norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_right (h x z) (norm_nonneg _))

/-- `ΠA = A - ∇φ` is summable for `A` of finite support. -/
theorem PiA_summable {ε : ℝ} (K : Construction N ε) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (hS : IsGappedLapInv K X So) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0) :
    Summable fun e => ‖A e - (phiA K.b X So A e.tgt - phiA K.b X So A e.1)‖ := by
  have hφ := phiA_summable K X So hS A s hA
  refine (((summable_norm_fin A s hA).add (summable_tgt _ hφ)).add (summable_fst _ hφ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun e => ?_
  refine (norm_sub_le _ _).trans ?_
  have := norm_sub_le (phiA K.b X So A e.tgt) (phiA K.b X So A e.1)
  linarith

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

theorem phiA_coarse {ε : ℝ} (K : Construction N ε) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (hS : IsGappedLapInv K X So) (A : Link ℤ → Lie N) (x : Pt ℤ) (hx : InCoarseZ K.b x) :
    phiA K.b X So A x = 0 := by
  unfold phiA TKer.apply
  refine (tsum_congr fun z => ?_).trans tsum_zero
  rw [hS.1 0 x z (Or.inl hx), zero_matAct]

/-- **`ΠA = A - ∇φ`** at `t⁰`. -/
theorem PiCirc_apply {ε : ℝ} (K : Construction N ε) (X : Lie N) (So : TKer N (Pt ℤ) (Pt ℤ))
    (hS : IsGappedLapInv K X So) (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0)
    (e : Link ℤ) :
    (PiCirc K X So).apply 0 A e =
      A e - (phiA K.b X So A e.tgt - phiA K.b X So A e.1) := by
  have hint := phiA_coarse K X So hS A
  unfold PiCirc
  rw [apply_sub _ _ _ _ s hA, one_apply]
  congr 1
  -- `(𝒟∘(S∘𝒟∘*))A = 𝒟∘((S∘𝒟∘*)A)`, `(S∘𝒟∘*)A = S∘(𝒟∘*A)`
  have h1 : ∀ x, (DcircPlus K X So).apply 0 A x = phiA K.b X So A x := fun x => by
    unfold DcircPlus phiA gA
    refine apply_mul_of _ _ _ _ (ends s) s (fun e' he' => by rw [hA e' he', YMFlow.Lib.Misc.matAct_zero])
      (fun e' he' z hz => by simp [TKer.adj, fineD_zero_eq_zero' K.b X s e' he' z hz]) (fun z hz => ?_)
      (fun z _ e' he' => by rw [hA e' he', YMFlow.Lib.Misc.matAct_zero])
    have := gA_eq_zero K.b X A s hA z hz
    unfold gA at this
    rw [this, YMFlow.Lib.Misc.matAct_zero]
  rw [← tsum_fineD_zero K.b X e _ hint]
  have h2 : ((fineD K.b X).mul (DcircPlus K X So)).apply 0 A e =
      (fineD K.b X).apply 0 ((DcircPlus K X So).apply 0 A) e := by
    refine apply_mul_of _ _ _ _ ({e.1, e.tgt} : Finset (Pt ℤ)) s
      (fun e' he' => by rw [hA e' he', YMFlow.Lib.Misc.matAct_zero])
      (fun e' _ x hx => by rw [fineD_zero_eq_zero K.b X e x hx, Matrix.zero_mul])
      (fun x hx => by rw [fineD_zero_eq_zero K.b X e x hx, zero_matAct])
      (fun x _ e' he' => by rw [hA e' he', YMFlow.Lib.Misc.matAct_zero])
  rw [h2]
  unfold TKer.apply
  exact tsum_congr fun x => by rw [show (∑' s', matAct (DcircPlus K X So 0 x s') (A s')) =
    (DcircPlus K X So).apply 0 A x from rfl, h1]

/-- Transport coordinates of a two-link field are the chart `exp(·)U^{(t)}` at the transported directions. -/
theorem transField_two (Y : Lie N) (t : ℝ) (e e' : Link ℤ) (u u' : Lie N) (τ : Fin 2 → ℝ) :
    transField Y t ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![u, u'] i)) =
      expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i)
        (![matAct (Upsilon Y t (ptR e.1) (midpt e)) u, matAct (Upsilon Y t (ptR e'.1) (midpt e')) u'] i))
        (magField Y t) := by
  funext l
  simp only [transField, expMul]
  congr 2
  rcases eq_or_ne l e with rfl | h1 <;> rcases eq_or_ne l e' with rfl | h2 <;>
    simp [Fin.sum_univ_two, atLink, YMFlow.Lib.SUChart.matAct_add,
      YMFlow.Lib.SUChart.matAct_smul, YMFlow.Lib.Misc.matAct_zero, *]

/-- **The `W`-part is `𝒦(t)`.** -/
theorem hterm_sum_eq_transK {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (Y : Lie N) (t : ℝ) (e e' : Link ℤ)
    (u u' : Lie N) :
    ∑' q : Pt ℤ × Finset (Link ℤ), hterm (W.a q.2) q.1 (magField Y t) e e'
        (matAct (Upsilon Y t (ptR e.1) (midpt e)) u) (matAct (Upsilon Y t (ptR e'.1) (midpt e')) u') =
      transK W Y t e e' u u' := by
  unfold transK
  refine tsum_congr fun q => ?_
  unfold hterm
  rw [dirDeriv_two, dirDeriv_two]
  simp only [transField_two]

/-- **The slice of the joint `Φ` at two fine links** is `PhiDiffZ` in the chart at `U^{(t/b²)}`. -/
theorem labDeriv_ff {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (t : ℝ)
    (e e' : Link ℤ) (α β : LieIdx N) :
    labDeriv (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) ![(.inl e, α), (.inl e', β)] =
    dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magField (fineX K.b X) t)
        (expMul A (magField (fineX K.b X) t))) 0 ![e, e']
      ![matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) (lieBasis N α),
        matAct (Upsilon (fineX K.b X) t (ptR e'.1) (midpt e')) (lieBasis N β)] := by
  unfold labDeriv
  rw [dirDeriv_two]
  congr 2
  funext τ
  have hF : jFine (∑ r, τ r • Pi.single ((![(.inl e, α), (.inl e', β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inl e, α), (.inl e', β)] : Fin 2 → JLab N) r).2)) =
      (0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (![e, e'] i) (![lieBasis N α, lieBasis N β] i) := by
    funext l
    simp [jFine, Fin.sum_univ_two, atLink, Pi.single_apply]
  have hC : jCoarse (∑ r, τ r • Pi.single ((![(.inl e, α), (.inl e', β)] : Fin 2 → JLab N) r).1
      (lieBasis N ((![(.inl e, α), (.inl e', β)] : Fin 2 → JLab N) r).2)) = 0 := by
    funext l
    simp [jCoarse, Fin.sum_univ_two, Pi.single_apply]
  beta_reduce
  rw [hF, hC, transField_two, YMFlow.Lib.Ward.transField_zero]
  rfl

theorem inner_matAct_left (M : LieEnd N) (Y Z : Lie N) :
    inner ℝ (matAct M Y) Z = inner ℝ Y (matAct M.transpose Z) := by
  rw [← YMFlow.Lib.Misc.parseval (matAct M Y) Z, ← YMFlow.Lib.Misc.parseval Y (matAct M.transpose Z)]
  simp only [YMFlow.Lib.Misc.inner_matAct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The transports are orthogonal. -/
theorem inner_matAct_Upsilon (X : Lie N) (t : ℝ) (x y : Dir → ℝ) (a b : Lie N) :
    inner ℝ (matAct (Upsilon X t x y) a) (matAct (Upsilon X t x y) b) = inner ℝ a b := by
  rw [inner_matAct_left, matAct_matAct, YMFlow.Lib.Misc.Upsilon_transpose, YMFlow.Lib.SUChart.Upsilon_inv,
    YMFlow.Lib.SUChart.matAct_one]

theorem norm_fineX_le (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) : ‖fineX K.b X‖ ≤ 1 := by
  have h3 : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  have hb : (1 : ℝ) ≤ (K.b : ℝ) ^ 2 := by nlinarith
  rw [fineX, norm_smul, hX, mul_one, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ hb

theorem KfQ0_symm {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (e e' : Link ℤ) : KfQ K W0 X 0 e' e = (KfQ K W0 X 0 e e').transpose := by
  unfold KfQ
  simp only [Pi.add_apply, Matrix.transpose_add]
  rw [Kker_zero_symm W0.toLocalTerms (norm_fineX_le K X hX), QQ_zero_symm]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- The window of `Q'` at the coarse link `f`: the links of `XB` translated by `bf`. -/
def qWin (K : Construction N ε) (f : Link ℤ) : Finset (Link ℤ) :=
  (XB K).image fun l => (l.1 + coarseZ K.b f.1, l.2)

theorem finite_qWin (K : Construction N ε) (e : Link ℤ) : {f : Link ℤ | e ∈ qWin K f}.Finite := by
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  refine (Set.Finite.biUnion (XB K).finite_toSet fun l _ =>
    (((Set.finite_singleton (e.1 - l.1)).preimage
      (YMFlow.Lib.Misc.coarseZ_injective hb).injOn).prod Set.finite_univ)).subset ?_
  intro f hf
  obtain ⟨l, hl, hle⟩ := Finset.mem_image.1 hf
  refine Set.mem_biUnion hl ?_
  simp only [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [← hle]
  exact (add_sub_cancel_left _ _).symm

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- The coordinates of `Lq`: `(t, b, v)`. -/
abbrev QSp (K : Construction N ε) : Type := ℝ × ((XB K → Lie N) × (XB K → Lie N))

/-- The base point `(t, 0, t w)` for the coarse link `f`: `w` is `A^{(1)}` of `fineX b X` read from `b f.1`. -/
def qPt (K : Construction N ε) (X : Lie N) (f : Link ℤ) (t : ℝ) : QSp K :=
  (t, (0, t • rB (XB K) (coarseZ K.b f.1) (magA1 (fineX K.b X))))

theorem qPt_zero (K : Construction N ε) (X : Lie N) (f : Link ℤ) : qPt K X f 0 = 0 := by
  simp only [qPt, zero_smul]; rfl

theorem contDiff_qPt (K : Construction N ε) (X : Lie N) (f : Link ℤ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (qPt K X f) :=
  contDiff_id.prodMk (contDiff_const.prodMk (contDiff_id.smul contDiff_const))

theorem tendsto_qPt (K : Construction N ε) (X : Lie N) (f : Link ℤ) : Tendsto (qPt K X f) (𝓝 0) (𝓝 0) := by
  have := ((contDiff_qPt K X f (k := 0)).continuous).tendsto 0
  rwa [qPt_zero] at this

/-- The direction of the link `e` with the value `Y`, transported. -/
def qDir (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (t : ℝ) (Y : Lie N) : QSp K :=
  (0, (rB (XB K) (coarseZ K.b f.1) (atLink e (matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) Y)), 0))

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

theorem qDir_eq_zero (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (t : ℝ) (Y : Lie N)
    (he : e ∉ qWin K f) : qDir K X f e t Y = 0 := by
  have h : rB (XB K) (coarseZ K.b f.1) (atLink e (matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) Y)) = 0 := by
    funext l
    simp only [rB, atLink, Pi.single_apply, Pi.zero_apply]
    rw [if_neg]
    intro hl
    exact he (Finset.mem_image.2 ⟨l.1, l.2, hl⟩)
  unfold qDir
  rw [h]
  rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- **The entry of `Q'` at `t`** (for `t` near `0`): `⟨u, Υ(m_f,x_f) DLq(qPt t)(qDir)⟩`. -/
def qEntry (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (u Y : Lie N) (t : ℝ) : ℝ :=
  inner ℝ u (matAct (Upsilon X t (midpt f) (ptR f.1))
    (fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t) (qDir K X f e t Y)))

/-- The matrix of `Q'` at `t` (for `t` near `0`). -/
def qMat (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (t : ℝ) : LieEnd N :=
  fun α γ => qEntry K X f e (lieBasis N α) (lieBasis N γ) t

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

theorem qMat_eq_zero_of_Fbox (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (hf : f ∉ Fbox e (K.R₀ * K.b))
    (t : ℝ) : qMat K X f e t = 0 := by
  have h : ∀ Y, qDir K X f e t Y = 0 := fun Y => by
    have := rv_SB_eq_zero K e f (matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) Y) hf
    unfold qDir
    unfold rv at this
    rw [this]
    rfl
  ext α β
  simp only [qMat, qEntry, h, map_zero, YMFlow.Lib.Misc.matAct_zero, inner_zero_right, Matrix.zero_apply]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

theorem transField_single (Y : Lie N) (t s : ℝ) (e : Link ℤ) (Z : Lie N) :
    transField Y t (0 + s • atLink e Z) =
      expMul (s • atLink e (matAct (Upsilon Y t (ptR e.1) (midpt e)) Z)) (magField Y t) := by
  funext e'
  simp only [transField, expMul, zero_add, Pi.smul_apply, atLink, Pi.single_apply]
  split_ifs with h
  · subst h; rw [YMFlow.Lib.SUChart.matAct_smul]
  · rw [smul_zero, YMFlow.Lib.Misc.matAct_zero]

/-- The function of `s` whose derivative is the entry of `Q'`, through `Lq`. -/
theorem qLine_eq (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (t s : ℝ) (Y : Lie N) :
    logSU (coarseQ K (transField (fineX K.b X) t (0 + s • atLink e Y)) f * (magField X t f)⁻¹) =
      Lq K f.2 (magA1 X f) (t, (s • (qDir K X f e t Y).2.1, (qPt K X f t).2.2)) := by
  rw [transField_single, YMFlow.Lib.Taylor.magField_eq (fineX K.b X), coarseQ, q_translate, magField_eq_expMul, rB_smul,
    rB_smul]
  unfold Lq qDir qPt
  rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

/-- `Lq` vanishes at `qPt t`: l.image (i). -/
theorem Lq_qPt (K : Construction N ε) (X : Lie N) (f : Link ℤ) (t : ℝ)
    (hq : K.q f.2 (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) = magField X t f) :
    Lq K f.2 (magA1 X f) (qPt K X f t) = 0 := by
  have h := qLine_eq K X f f t 0 0
  rw [zero_smul, add_zero, YMFlow.Lib.Ward.transField_zero, zero_smul] at h
  have e1 : ((t, ((0 : XB K → Lie N), (qPt K X f t).2.2)) : QSp K) = qPt K X f t := rfl
  rw [e1] at h
  rw [← h]
  unfold coarseQ
  rw [hq, mul_inv_cancel, YMFlow.Lib.SUChart.logSU_one]

/-- **The coarse term of the second derivative** at two fine links, for `t` near `0`. -/
theorem hterm_rho_qMat (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (f e e' : Link ℤ) (α β : LieIdx N) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Rρ K f.2 (magA1 X f)) (qPt K X f t) ∧
      hterm (gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magField (fineX K.b X) t) e e'
        (matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) (lieBasis N α))
        (matAct (Upsilon (fineX K.b X) t (ptR e'.1) (midpt e')) (lieBasis N β)) =
      ((qMat K X f e t).transpose * qMat K X f e' t) α β := by
  have hq1 := YMFlow.Lib.Misc.q_one K f.2
  have hR2 := (contDiffAt_Rρ K f.2 (magA1 X f) 2).eventually (by simp)
  have hL2 := (contDiffAt_Lq K f.2 (magA1 X f) hq1 2).eventually (by simp)
  have hE := (Rρ_eq_near K f.2 (magA1 X f) hq1).eventually_nhds
  have hc := tendsto_qPt K X f
  filter_upwards [hc.eventually hR2, hc.eventually hL2, hc.eventually hE, eventually_hq K X hX f] with t h1 h2 h3 h4
  refine ⟨h1, ?_⟩
  have hD : ContDiffAt ℝ 2 (Rρ K f.2 (magA1 X f))
      (t, (0, rB (XB K) (coarseZ K.b f.1) (t • magA1 (fineX K.b X)))) := by
    rw [rB_smul]; exact h1
  rw [magField_eq_expMul X t f, YMFlow.Lib.Taylor.magField_eq (fineX K.b X) t,
    hterm_rho_eq K f.2 (magA1 X f) t (coarseZ K.b f.1) (t • magA1 (fineX K.b X)) e e' _ _ hD, rB_smul]
  rw [Ψρ2_eq_inner K f.2 (magA1 X f) _ _ _ t h3 h2 (Lq_qPt K X f t h4)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, qMat, qEntry]
  rw [YMFlow.Lib.Misc.parseval, inner_matAct_Upsilon]
  rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

theorem hasDerivAt_qLine (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (t : ℝ) (u Y : Lie N)
    (hD : DifferentiableAt ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t)) :
    HasDerivAt (fun s : ℝ => inner ℝ u (matAct (Upsilon X t (midpt f) (ptR f.1))
      (logSU (coarseQ K (transField (fineX K.b X) t (0 + s • atLink e Y)) f * (magField X t f)⁻¹))))
      (qEntry K X f e u Y t) 0 := by
  simp only [qLine_eq]
  set β := (qDir K X f e t Y).2.1
  set w := (qPt K X f t).2.2
  have hc : HasDerivAt (fun s : ℝ => ((t, (s • β, w)) : QSp K)) ((0 : ℝ), (β, (0 : XB K → Lie N))) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((?_ : HasDerivAt (fun s : ℝ => s • β) β 0).prodMk (hasDerivAt_const _ _))
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const β
  have hD' : HasFDerivAt (Lq K f.2 (magA1 X f)) (fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t))
      ((t, ((0 : ℝ) • β, w)) : QSp K) := by
    rw [zero_smul]; exact hD.hasFDerivAt
  have h2 := hD'.comp_hasDerivAt (0 : ℝ) hc
  set L : Lie N →L[ℝ] ℝ := (innerSL ℝ u).comp (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt f) (ptR f.1)))
  have h3 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  exact h3

theorem contDiff_qDir (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (Y : Lie N) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t => qDir K X f e t Y) := by
  have hg : ContDiff ℝ k (fun t : ℝ => ((t, Y) : ℝ × Lie N)) := contDiff_id.prodMk contDiff_const
  have hy0 := (YMFlow.Lib.Ward.contDiff_matAct_Upsilon (fineX K.b X) (ptR e.1) (midpt e)).comp hg
  have hy : ContDiff ℝ k (fun t => matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) Y) := hy0
  refine contDiff_const.prodMk (ContDiff.prodMk ?_ contDiff_const)
  refine contDiff_pi.2 fun l => ?_
  simp only [rB, atLink, Pi.single_apply]
  split_ifs
  · exact hy
  · exact contDiff_const

theorem contDiffAt_fderiv_Lq (K : Construction N ε) (X : Lie N) (f : Link ℤ) (k : ℕ) :
    ContDiffAt ℝ k (fun t => fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t)) 0 := by
  have hF : ContDiffAt ℝ k (fderiv ℝ (Lq K f.2 (magA1 X f))) 0 :=
    (contDiffAt_Lq K f.2 _ (YMFlow.Lib.Misc.q_one K f.2) (k + 1)).fderiv_right (by push_cast; exact le_rfl)
  rw [← qPt_zero K X f] at hF
  exact hF.comp 0 (contDiff_qPt K X f).contDiffAt

/-- **The entries of `Q'` are smooth in `t`** at `0`. -/
theorem contDiffAt_qEntry (K : Construction N ε) (X : Lie N) (f e : Link ℤ) (u Y : Lie N) (k : ℕ) :
    ContDiffAt ℝ k (qEntry K X f e u Y) 0 := by
  have h2 : ContDiffAt ℝ k (fun t => fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t) (qDir K X f e t Y)) 0 :=
    (contDiffAt_fderiv_Lq K X f k).clm_apply (contDiff_qDir K X f e Y).contDiffAt
  have hg : ContDiffAt ℝ k (fun t : ℝ => ((t, fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t) (qDir K X f e t Y)) :
      ℝ × Lie N)) 0 := contDiffAt_id.prodMk h2
  have h30 := (YMFlow.Lib.Ward.contDiff_matAct_Upsilon X (midpt f) (ptR f.1)).contDiffAt.comp (0 : ℝ) hg
  have h3 : ContDiffAt ℝ k (fun t => matAct (Upsilon X t (midpt f) (ptR f.1))
      (fderiv ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t) (qDir K X f e t Y))) 0 := h30
  exact contDiffAt_const.inner ℝ h3

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

theorem contDiffAt_qMatT_mul (K : Construction N ε) (X : Lie N) (f e e' : Link ℤ) (α β : LieIdx N) (k : ℕ) :
    ContDiffAt ℝ k (fun t => ((qMat K X f e t).transpose * qMat K X f e' t) α β) 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffAt.sum fun γ _ => (contDiffAt_qEntry K X f e _ _ k).mul (contDiffAt_qEntry K X f e' _ _ k)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
variable {N : ℕ} {ε : ℝ}

/-- Near `t = 0`, `Lq` is differentiable at `qPt t`. -/
theorem eventually_differentiableAt_Lq (K : Construction N ε) (X : Lie N) (f : Link ℤ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (Lq K f.2 (magA1 X f)) (qPt K X f t) := by
  have hL1 := (contDiffAt_Lq K f.2 (magA1 X f) (YMFlow.Lib.Misc.q_one K f.2) 1).eventually (by simp)
  filter_upwards [(tendsto_qPt K X f).eventually hL1] with t ht
  exact ht.differentiableAt (by norm_num)

/-- **The entries of `Q'` are the Taylor coefficients of `qEntry`.** -/
theorem QprimeKer_eq (K : Construction N ε) (X : Lie N) (n : Fin 3) (f e : Link ℤ) (α β : LieIdx N) :
    QprimeKer K X n f e α β = taylorCoeff n (qEntry K X f e (lieBasis N α) (lieBasis N β)) := by
  unfold QprimeKer
  refine YMFlow.Lib.Misc.taylorCoeff_congr ?_ n
  filter_upwards [eventually_differentiableAt_Lq K X f] with t ht
  rw [YMFlow.Lib.Taylor.fin1_eq, YMFlow.Lib.Taylor.fin1_eq]
  exact dirDeriv_one _ 0 e _ (hasDerivAt_qLine K X f e t _ _ ht)

theorem qMat_tcM (K : Construction N ε) (X : Lie N) (n : Fin 3) (f e : Link ℤ) :
    QprimeKer K X n f e = tcM n (fun t => qMat K X f e t) := by
  ext α β
  rw [QprimeKer_eq]
  rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.Lib.Taylor
open scoped Topology
open Filter
variable {N : ℕ} {ε : ℝ}

theorem QprimeKer_eq_zero_of_Fbox (K : Construction N ε) (X : Lie N) (n : Fin 3) (f e : Link ℤ)
    (hf : f ∉ Fbox e (K.R₀ * K.b)) : QprimeKer K X n f e = 0 := by
  rw [qMat_tcM, show (fun t => qMat K X f e t) = fun _ => 0 from funext (qMat_eq_zero_of_Fbox K X f e hf),
    tcM_zero_fun]

end YMFlow.Lib.Ward
