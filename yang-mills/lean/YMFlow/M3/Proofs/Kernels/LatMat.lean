module

public import YMFlow.M3.Proofs.Kernels.LatSite

/-!
# l.kernels, helper: the product of a summable kernel with a lattice extension

`f` translation invariant with all moments, `g(s',s'') = Re G(m_{s'} - m_{s''})` with `G ≡ s·ext_n(σ)` modulo
polynomials on the cosets: then the entries of the magnetic convolution `conv f g` are the real parts of a function
`H(m_s - m_{s''})` with `H ≡ s·ext_{n+2}(Σ A^e B_e)` (rules (E2), (E3) term by term).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ} {L L' : Set (Dir → ℝ)}

lemma SymBd.mono {a a' : ℤ} {σ : (Dir → ℝ) → ℂ} (h : SymBd a σ) (ha : a' ≤ a) : SymBd a' σ := by
  refine ⟨h.1, ?_⟩
  obtain ⟨C, hC⟩ := h.2
  refine ⟨max C 0, fun k hk hk1 => (hC k hk hk1).trans ?_⟩
  have h0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge h0 hk1 (by exact_mod_cast ha))
    (by positivity) (le_max_right _ _)

lemma symBd_zero (a : ℤ) : SymBd a fun _ => (0 : ℂ) :=
  ⟨continuousOn_const, 0, fun k _ _ => by simp⟩

lemma SymBd.sum {ι : Type*} (s : Finset ι) {a : ℤ} {σ : ι → (Dir → ℝ) → ℂ} (h : ∀ i ∈ s, SymBd a (σ i)) :
    SymBd a fun k => ∑ i ∈ s, σ i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using symBd_zero a
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma ext_sum (hχ : IsCutoff χ) {ι : Type*} (s : Finset ι) {a : ℤ} {σ : ι → (Dir → ℝ) → ℂ}
    (h : ∀ i ∈ s, SymBd a (σ i)) {n : ℕ} (han : 0 < a + n + 4) (d : Dir → ℝ) :
    ext χ n (fun k => ∑ i ∈ s, σ i k) d = ∑ i ∈ s, ext χ n (σ i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := ext_const_mul χ n 0 (fun _ => (0 : ℂ)) d
    simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ext_add hχ (h i (Finset.mem_insert_self i s)) (SymBd.sum s fun j hj => h j (Finset.mem_insert_of_mem hj))
      han han, ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-! ## One weight -/

/-- `w(u,v)^e/e!`. -/
def wE (e : ℕ) (u v : Dir → ℝ) : ℝ := wW u v ^ e / e.factorial

/-- The symbol of the term with the weight `w^e/e!`. -/
def Bsym (e : ℕ) (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (σ : (Dir → ℝ) → ℂ) : (Dir → ℝ) → ℂ :=
  match e with
  | 0 => fun k => symb c u k * σ k
  | 1 => B1 c u σ
  | _ => B2 c u σ

lemma symBd_B1 {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L) {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) :
    SymBd (a - 1) (B1 c u σ) := by
  have h := (((hG.bd1 1).symb_mul (hp.cU 0)).sub ((hG.bd1 0).symb_mul (hp.cU 1))).const_mul ((1 / 2 : ℂ) * I)
  refine ⟨h.1.congr fun k _ => ?_, ?_⟩
  · simp only [B1]
  · obtain ⟨C, hC⟩ := h.2
    exact ⟨C, fun k hk hk1 => by simpa only [B1] using hC k hk hk1⟩

lemma symBd_B2 {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L) {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) :
    SymBd (a - 2) (B2 c u σ) := by
  have h := ((((hG.bd2 1 1).symb_mul ((hp.cU 0).cU 0)).sub
    (((hG.bd2 1 0).symb_mul ((hp.cU 1).cU 0)).const_mul 2)).add
      ((hG.bd2 0 0).symb_mul ((hp.cU 1).cU 1))).const_mul ((1 / 8 : ℂ) * (I * I))
  refine ⟨h.1.congr fun k _ => ?_, ?_⟩
  · simp only [B2]; ring
  · obtain ⟨C, hC⟩ := h.2
    refine ⟨C, fun k hk hk1 => ?_⟩
    have := hC k hk hk1
    have e : B2 c u σ k = (1 / 8 : ℂ) * (I * I) * (symb (cU (cU c u 0) u 0) u k * pd 1 (pd 1 σ) k -
        2 * (symb (cU (cU c u 1) u 0) u k * pd 0 (pd 1 σ) k) + symb (cU (cU c u 1) u 1) u k * pd 0 (pd 0 σ) k) := by
      simp only [B2]; ring
    rw [e]; exact this

lemma symBd_Bsym {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L) {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u)
    {e : ℕ} (he : e ≤ 2) : SymBd (a - 2) (Bsym e c u σ) := by
  interval_cases e
  · exact (hG.bd0.symb_mul hp).mono (by omega)
  · exact (symBd_B1 hG hp).mono (by omega)
  · exact symBd_B2 hG hp

lemma convE (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L') {n : ℕ} (han : 0 < a + n + 4)
    {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) {F : (Dir → ℝ) → ℂ} {s : ℂ}
    (hF : EqP L' F fun d => s * ext χ n σ d) (hL : ∀ d ∈ L, ∀ z, d - u z ∈ L') {e : ℕ} (he : e ≤ 2) :
    (∀ d ∈ L, Summable fun z => c z * ((wE e (u z) (d - u z) : ℂ) * F (d - u z))) ∧
      EqP L (fun d => ∑' z, c z * ((wE e (u z) (d - u z) : ℂ) * F (d - u z)))
        (fun d => s * ext χ (n + 2) (Bsym e c u σ) d) := by
  interval_cases e
  · obtain ⟨h1, h2⟩ := conv_w0 hχ hG.bd0 han hp hF hL
    have ee : ∀ d z, c z * ((wE 0 (u z) (d - u z) : ℂ) * F (d - u z)) = c z * F (d - u z) := fun d z => by
      simp [wE]
    refine ⟨fun d hd => (h1 d hd).congr fun z => (ee d z).symm, ?_⟩
    simp only [ee]
    refine h2.trans ((eqP_ext_mono hχ (hG.bd0.symb_mul hp) (by omega)
      (by push_cast; omega)).const_mul s)
  · obtain ⟨h1, h2⟩ := conv_w1 hχ hG han hp hF hL
    have ee : ∀ d z, c z * ((wE 1 (u z) (d - u z) : ℂ) * F (d - u z)) =
        c z * ((wW (u z) (d - u z) : ℂ) * F (d - u z)) := fun d z => by simp [wE]
    refine ⟨fun d hd => (h1 d hd).congr fun z => (ee d z).symm, ?_⟩
    simp only [ee]
    refine h2.trans ((eqP_ext_mono hχ (symBd_B1 hG hp) (by push_cast; omega) (by push_cast; omega)).const_mul s)
  · obtain ⟨h1, h2⟩ := conv_w2 hχ hG han hp hF hL
    have ee : ∀ d z, c z * ((wE 2 (u z) (d - u z) : ℂ) * F (d - u z)) =
        c z * ((wW (u z) (d - u z) ^ 2 / 2 : ℝ) * F (d - u z)) := fun d z => by simp [wE]
    exact ⟨fun d hd => (h1 d hd).congr fun z => (ee d z).symm, by simp only [ee]; exact h2⟩

/-! ## Summation over the sites -/

variable {S S' S'' T T' T'' : Type}

lemma summable_site {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [Fintype T] [DecidableEq T]
    (Ls : LatSite S T) (H : S → E) (hH : ∀ τ, Summable fun y => H (Ls.site y τ)) : Summable H := by
  rw [← Ls.equiv.symm.summable_iff]
  have e1 : ∀ p : Pt ℤ × T, H (Ls.equiv.symm p) = H (Ls.site p.1 p.2) := fun p => rfl
  simp only [Function.comp_def, e1]
  have : (fun p : Pt ℤ × T => H (Ls.site p.1 p.2)) = fun p => ∑ τ, if p.2 = τ then H (Ls.site p.1 τ) else 0 := by
    funext p; simp
  rw [this]
  refine summable_sum fun τ _ => ?_
  have hinj : Function.Injective fun y : Pt ℤ => (y, τ) := fun y y' h => by simpa using h
  have h2 := (summable_extend_zero (f := fun y => H (Ls.site y τ)) hinj).2 (hH τ)
  refine h2.congr fun p => ?_
  obtain ⟨y, τ0⟩ := p
  by_cases h : τ0 = τ
  · subst h
    rw [hinj.extend_apply]
    simp
  · rw [Function.extend_apply']
    · simp [h]
    · rintro ⟨y', hy'⟩
      exact h (congrArg Prod.snd hy').symm

/-- A real sum over the sites as the real part of the sums over the types and the cells `z₀ - y`. -/
lemma tsum_site_re [Fintype T] [DecidableEq T] (Ls : LatSite S T) (H : S → ℝ) (C : T → Pt ℤ → ℂ) (z0 : Pt ℤ)
    (hC : ∀ τ, Summable (C τ)) (hH : ∀ τ y, H (Ls.site (z0 - y) τ) = (C τ y).re) :
    Summable H ∧ ∑' s, H s = ∑ τ, (∑' y, C τ y).re := by
  have hs : ∀ τ, Summable fun y => H (Ls.site (z0 - y) τ) := fun τ =>
    (Complex.reCLM.summable (hC τ)).congr fun y => (hH τ y).symm
  have hs' : ∀ τ, Summable fun y => H (Ls.site y τ) := fun τ => by
    have := (Equiv.subLeft z0).summable_iff.2 (hs τ)
    refine this.congr fun y => ?_
    simp [Equiv.subLeft]
  refine ⟨summable_site Ls H hs', ?_⟩
  rw [tsum_site Ls H hs' z0]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Complex.re_tsum (hC τ)]
  exact tsum_congr fun y => hH τ y

/-! ## The entries of the convolution -/

lemma wA_eq_wW (x y z : Dir → ℝ) : Lib.Resolvent.wA x y z = wW (x - y) (y - z) := by
  rw [wA_eq]; simp only [wW, Pi.sub_apply]

lemma convTerm_apply (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    (f : ℕ → S → S' → LieEnd N) (g : ℕ → S' → S'' → LieEnd N) (m : ℕ) (s : S) (s' : S') (s'' : S'')
    (α β : LieIdx N) :
    Lib.Resolvent.convTerm X dS dS' dS'' f g m s s' s'' α β = ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1),
      ∑ γ, ∑ δ, (adMat X ^ e) α γ * (wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') *
        (f a s s' γ δ * g (m - e - a) s' s'' δ β)) := by
  simp only [Lib.Resolvent.convTerm, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [wA_eq_wW, wE]
  ring

lemma mat_tsum_apply {β : Type} {F : β → LieEnd N} (hF : Summable F) (a b : LieIdx N) :
    (∑' x, F x) a b = ∑' x, F x a b :=
  ((Pi.hasSum.1 (Pi.hasSum.1 hF.hasSum a)) b).tsum_eq.symm

/-- The complex function of the displacement whose real parts are the entries of the convolution. -/
def HH (X : Lie N) (Ls : LatSite S T) (Ls' : LatSite S' T') [Fintype T'] (f : ℕ → S → S' → LieEnd N)
    (Gf : ℕ → T' → T'' → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ) (m : ℕ) (τ : T) (τ'' : T'') (α β : LieIdx N)
    (d : Dir → ℝ) : ℂ :=
  ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ, ∑ τ',
    (((adMat X ^ e) α γ : ℝ) : ℂ) * ∑' y, cKer Ls Ls' (f a) τ τ' γ δ y *
      ((wE e (uY Ls Ls' τ τ' y) (d - uY Ls Ls' τ τ' y) : ℂ) * Gf (m - e - a) τ' τ'' δ β (d - uY Ls Ls' τ τ' y))

section Entry

variable [Fintype T'] [DecidableEq T'] {dS : SiteData S} {dS' : SiteData S'}
    {dS'' : SiteData S''} {Ls : LatSite S T} {Ls' : LatSite S' T'} {Ls'' : LatSite S'' T''}
    {f : ℕ → S → S' → LieEnd N} {g : ℕ → S' → S'' → LieEnd N}
    {Gf : ℕ → T' → T'' → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ}

lemma conv_key (hp : dS.pos = Ls.pos) (hp' : dS'.pos = Ls'.pos) (hp'' : dS''.pos = Ls''.pos)
    {f0 : S → S' → LieEnd N} (hf : TIK Ls Ls' f0) (b e : ℕ) (s : S) (s'' : S'') (γ δ β : LieIdx N)
    (hg : ∀ s', g b s' s'' δ β = (Gf b (Ls'.ty s') (Ls''.ty s'') δ β (Ls'.pos s' - Ls''.pos s'')).re)
    (hs : ∀ τ', Summable fun y => cKer Ls Ls' f0 (Ls.ty s) τ' γ δ y *
      ((wE e (uY Ls Ls' (Ls.ty s) τ' y) (Ls.pos s - Ls''.pos s'' - uY Ls Ls' (Ls.ty s) τ' y) : ℂ) *
        Gf b τ' (Ls''.ty s'') δ β (Ls.pos s - Ls''.pos s'' - uY Ls Ls' (Ls.ty s) τ' y))) :
    Summable (fun s' => wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') * (f0 s s' γ δ * g b s' s'' δ β)) ∧
      ∑' s', wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') * (f0 s s' γ δ * g b s' s'' δ β) =
        ∑ τ', (∑' y, cKer Ls Ls' f0 (Ls.ty s) τ' γ δ y *
          ((wE e (uY Ls Ls' (Ls.ty s) τ' y) (Ls.pos s - Ls''.pos s'' - uY Ls Ls' (Ls.ty s) τ' y) : ℂ) *
            Gf b τ' (Ls''.ty s'') δ β (Ls.pos s - Ls''.pos s'' - uY Ls Ls' (Ls.ty s) τ' y))).re := by
  refine tsum_site_re Ls' _ _ (Ls.cell s) hs fun τ' y => ?_
  have h1 := pos_sub_site Ls Ls' s y τ'
  have h2 : Ls'.pos (Ls'.site (Ls.cell s - y) τ') - Ls''.pos s'' =
      Ls.pos s - Ls''.pos s'' - uY Ls Ls' (Ls.ty s) τ' y := by
    rw [← h1]; abel
  rw [hp, hp', hp'', h1, h2, ← TIK.apply_site hf, hg, Ls'.ty_site, h2]
  simp only [Complex.re_ofReal_mul]
  ring

lemma conv_entry (X : Lie N) (hp : dS.pos = Ls.pos) (hp' : dS'.pos = Ls'.pos) (hp'' : dS''.pos = Ls''.pos)
    (hf : ∀ a, TIK Ls Ls' (f a))
    (hg : ∀ b s' s'' δ β, g b s' s'' δ β = (Gf b (Ls'.ty s') (Ls''.ty s'') δ β (Ls'.pos s' - Ls''.pos s'')).re)
    (m : ℕ) (s : S) (s'' : S'')
    (hs : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ β τ', Summable fun y => cKer Ls Ls' (f a) (Ls.ty s) τ' γ δ y *
      ((wE e (uY Ls Ls' (Ls.ty s) τ' y) (Ls.pos s - Ls''.pos s'' - uY Ls Ls' (Ls.ty s) τ' y) : ℂ) *
        Gf (m - e - a) τ' (Ls''.ty s'') δ β (Ls.pos s - Ls''.pos s'' - uY Ls Ls' (Ls.ty s) τ' y)))
    (α β : LieIdx N) :
    Lib.Resolvent.conv X dS dS' dS'' f g m s s'' α β =
      (HH X Ls Ls' f Gf m (Ls.ty s) (Ls''.ty s'') α β (Ls.pos s - Ls''.pos s'')).re := by
  have key : ∀ e ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (m - e + 1), ∀ γ δ β, _ := fun e he a ha γ δ β =>
    conv_key hp hp' hp'' (hf a) (m - e - a) e s s'' γ δ β (fun s' => hg _ s' s'' δ β)
      (hs e (by have := Finset.mem_range.1 he; omega) a (by have := Finset.mem_range.1 ha; omega) γ δ β)
  have hT : ∀ α β, ∀ e ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (m - e + 1), ∀ γ δ,
      Summable fun s' => (adMat X ^ e) α γ * (wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') *
        (f a s s' γ δ * g (m - e - a) s' s'' δ β)) := fun α β e he a ha γ δ =>
    (key e he a ha γ δ β).1.mul_left _
  have hM : Summable fun s' => Lib.Resolvent.convTerm X dS dS' dS'' f g m s s' s'' := by
    refine Lib.Resolvent.summable_mat fun α β => ?_
    simp only [convTerm_apply]
    exact summable_sum fun e he => summable_sum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
      hT α β e he a ha γ δ
  rw [Lib.Resolvent.conv, mat_tsum_apply hM]
  simp only [convTerm_apply]
  rw [Summable.tsum_finsetSum fun e he => summable_sum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
    hT α β e he a ha γ δ]
  simp only [HH, Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Summable.tsum_finsetSum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ => hT α β e he a ha γ δ]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Summable.tsum_finsetSum fun γ _ => summable_sum fun δ _ => hT α β e he a ha γ δ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Summable.tsum_finsetSum fun δ _ => hT α β e he a ha γ δ]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [tsum_mul_left, (key e he a ha γ δ β).2, Finset.mul_sum]

end Entry

/-- The symbol of the convolution. -/
def SS (X : Lie N) (Ls : LatSite S T) (Ls' : LatSite S' T') [Fintype T'] (f : ℕ → S → S' → LieEnd N)
    (σ : ℕ → T' → T'' → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ) (m : ℕ) (τ : T) (τ'' : T'') (α β : LieIdx N)
    (k : Dir → ℝ) : ℂ :=
  ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ, ∑ τ',
    (((adMat X ^ e) α γ : ℝ) : ℂ) * Bsym e (cKer Ls Ls' (f a) τ τ' γ δ) (uY Ls Ls' τ τ') (σ (m - e - a) τ' τ'' δ β) k

section Sym

variable [Fintype T'] {Ls : LatSite S T} {Ls' : LatSite S' T'} {Ls'' : LatSite S'' T''}
    {f : ℕ → S → S' → LieEnd N} {Gf σ : ℕ → T' → T'' → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ} {a0 : ℤ} {n : ℕ}
    {sc : ℂ}

lemma mem_range_le {m e a : ℕ} (he : e ∈ Finset.range (m + 1)) (ha : a ∈ Finset.range (m - e + 1)) :
    e ≤ m ∧ a ≤ m - e := by
  have := Finset.mem_range.1 he; have := Finset.mem_range.1 ha; omega

lemma HH_eqP (hχ : IsCutoff χ) (X : Lie N) (hm : ∀ a ≤ 2, MomK Ls Ls' (f a))
    (hG : ∀ b ≤ 2, ∀ τ' τ'' δ β, Good a0 (σ b τ' τ'' δ β) (coset Ls' Ls'' τ' τ''))
    (hGf : ∀ b ≤ 2, ∀ τ' τ'' δ β, EqP (coset Ls' Ls'' τ' τ'') (Gf b τ' τ'' δ β) fun d => sc * ext χ n (σ b τ' τ'' δ β) d)
    (han : 0 < a0 + n + 4) {m : ℕ} (hm2 : m ≤ 2) (τ : T) (τ'' : T'') (α β : LieIdx N) :
    (∀ d ∈ coset Ls Ls'' τ τ'', ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', Summable fun y => cKer Ls Ls' (f a) τ τ' γ δ y *
      ((wE e (uY Ls Ls' τ τ' y) (d - uY Ls Ls' τ τ' y) : ℂ) * Gf (m - e - a) τ' τ'' δ β (d - uY Ls Ls' τ τ' y))) ∧
    EqP (coset Ls Ls'' τ τ'') (HH X Ls Ls' f Gf m τ τ'' α β)
      (fun d => sc * ext χ (n + 2) (SS X Ls Ls' f σ m τ τ'' α β) d) := by
  have hc : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', _ := fun e he a ha γ δ τ' =>
    convE (L := coset Ls Ls'' τ τ'') hχ (hG (m - e - a) (by omega) τ' τ'' δ β) han (hm a (by omega) τ τ' γ δ)
      (hGf (m - e - a) (by omega) τ' τ'' δ β) (fun d hd y => coset_sub Ls Ls' Ls'' τ' hd y) (e := e) (by omega)
  refine ⟨fun d hd e he a ha γ δ τ' => (hc e he a ha γ δ τ').1 d hd, ?_⟩
  have hB : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', SymBd (a0 - 2) fun k => (((adMat X ^ e) α γ : ℝ) : ℂ) *
      Bsym e (cKer Ls Ls' (f a) τ τ' γ δ) (uY Ls Ls' τ τ') (σ (m - e - a) τ' τ'' δ β) k :=
    fun e he a ha γ δ τ' => (symBd_Bsym (hG (m - e - a) (by omega) τ' τ'' δ β) (hm a (by omega) τ τ' γ δ)
      (by omega)).const_mul _
  have han' : 0 < a0 - 2 + ((n + 2 : ℕ) : ℤ) + 4 := by push_cast; omega
  refine (EqP.sum _ fun e he => EqP.sum _ fun a ha => EqP.sum _ fun γ _ => EqP.sum _ fun δ _ =>
    EqP.sum _ fun τ' _ => (hc e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ').2.const_mul _).trans
    (EqP.of_eq fun d _ => ?_)
  unfold SS
  rw [ext_sum hχ _ (fun e he => SymBd.sum _ fun a ha => SymBd.sum _ fun γ _ => SymBd.sum _ fun δ _ =>
    SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [ext_sum hχ _ (fun a ha => SymBd.sum _ fun γ _ => SymBd.sum _ fun δ _ =>
    SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ext_sum hχ _ (fun γ _ => SymBd.sum _ fun δ _ =>
    SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [ext_sum hχ _ (fun δ _ => SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ')
    han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [ext_sum hχ _ (fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [ext_const_mul]
  ring

end Sym

/-! ## The mirror case: the lattice extension on the left -/

section Right

/-- Translation invariance seen from the second site. -/
def TIKR (L : LatSite S T) (L' : LatSite S' T') (f : S → S' → LieEnd N) : Prop :=
  ∀ s s', f s s' = f (L.site (L.cell s - L'.cell s') (L.ty s)) (L'.site 0 (L'.ty s'))

/-- The coefficients at the displacements `uY` seen from the second site. -/
def cKerR (L : LatSite S T) (L' : LatSite S' T') (f : S → S' → LieEnd N) (τ : T) (τ' : T') (γ δ : LieIdx N)
    (y : Pt ℤ) : ℂ :=
  ((f (L.site y τ) (L'.site 0 τ') γ δ : ℝ) : ℂ)

/-- The moments seen from the second site. -/
def MomKR (L : LatSite S T) (L' : LatSite S' T') (f : S → S' → LieEnd N) : Prop :=
  ∀ τ τ' γ δ, Mom (cKerR L L' f τ τ' γ δ) (uY L L' τ τ')

lemma TIKR.apply_site {L : LatSite S T} {L' : LatSite S' T'} {f : S → S' → LieEnd N} (hf : TIKR L L' f)
    (s' : S') (y : Pt ℤ) (τ : T) (γ δ : LieIdx N) :
    ((f (L.site (L'.cell s' + y) τ) s' γ δ : ℝ) : ℂ) = cKerR L L' f τ (L'.ty s') γ δ y := by
  rw [hf, L.cell_site, L.ty_site, cKerR]
  congr 5
  abel

lemma pos_sub_siteR (L : LatSite S T) (L' : LatSite S' T') (s' : S') (y : Pt ℤ) (τ : T) :
    L.pos (L.site (L'.cell s' + y) τ) - L'.pos s' = uY L L' τ (L'.ty s') y := by
  simp only [LatSite.pos, uY, L.cell_site, L.ty_site, Lib.Misc.ptR_add]
  abel

lemma coset_subR (L : LatSite S T) (L' : LatSite S' T') (L'' : LatSite S'' T'') {τ : T} {τ'' : T''} (τ' : T')
    {d : Dir → ℝ} (hd : d ∈ coset L L'' τ τ'') (y : Pt ℤ) : d - uY L' L'' τ' τ'' y ∈ coset L L' τ τ' := by
  obtain ⟨z, rfl⟩ := hd
  exact ⟨z - y, by simp only [uY, ptR_sub]; abel⟩

lemma tsum_site_re' [Fintype T] [DecidableEq T] (Ls : LatSite S T) (H : S → ℝ) (C : T → Pt ℤ → ℂ) (z0 : Pt ℤ)
    (hC : ∀ τ, Summable (C τ)) (hH : ∀ τ y, H (Ls.site (z0 + y) τ) = (C τ y).re) :
    Summable H ∧ ∑' s, H s = ∑ τ, (∑' y, C τ y).re := by
  have hC' : ∀ τ, Summable fun y => C τ (-y) := fun τ => (Equiv.neg (Pt ℤ)).summable_iff.2 (hC τ)
  obtain ⟨h1, h2⟩ := tsum_site_re Ls H (fun τ y => C τ (-y)) z0 hC' fun τ y => by
    rw [← hH τ (-y), sub_eq_add_neg]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun τ _ => ?_)⟩
  exact congrArg Complex.re ((Equiv.neg (Pt ℤ)).tsum_eq (C τ))

lemma wE_swap (e : ℕ) (u v : Dir → ℝ) : wE e v u = (-1) ^ e * wE e u v := by
  simp only [wE, wW]
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

variable [Fintype T'] [DecidableEq T'] {dS : SiteData S} {dS' : SiteData S'}
    {dS'' : SiteData S''} {Ls : LatSite S T} {Ls' : LatSite S' T'} {Ls'' : LatSite S'' T''}
    {f : ℕ → S → S' → LieEnd N} {g : ℕ → S' → S'' → LieEnd N}
    {Gf : ℕ → T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ}

lemma conv_keyR (hp : dS.pos = Ls.pos) (hp' : dS'.pos = Ls'.pos) (hp'' : dS''.pos = Ls''.pos)
    {g0 : S' → S'' → LieEnd N} (hg : TIKR Ls' Ls'' g0) (b e : ℕ) (s : S) (s'' : S'') (γ δ β : LieIdx N)
    (hf : ∀ s', f b s s' γ δ = (Gf b (Ls.ty s) (Ls'.ty s') γ δ (Ls.pos s - Ls'.pos s')).re)
    (hs : ∀ τ', Summable fun y => cKerR Ls' Ls'' g0 τ' (Ls''.ty s'') δ β y *
      ((((-1) ^ e * wE e (uY Ls' Ls'' τ' (Ls''.ty s'') y) (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y)
        : ℝ) : ℂ) * Gf b (Ls.ty s) τ' γ δ (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y))) :
    Summable (fun s' => wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') * (f b s s' γ δ * g0 s' s'' δ β)) ∧
      ∑' s', wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') * (f b s s' γ δ * g0 s' s'' δ β) =
        ∑ τ', (∑' y, cKerR Ls' Ls'' g0 τ' (Ls''.ty s'') δ β y *
          ((((-1) ^ e * wE e (uY Ls' Ls'' τ' (Ls''.ty s'') y)
            (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y) : ℝ) : ℂ) *
            Gf b (Ls.ty s) τ' γ δ (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y))).re := by
  refine tsum_site_re' Ls' _ _ (Ls''.cell s'') hs fun τ' y => ?_
  have h1 := pos_sub_siteR Ls' Ls'' s'' y τ'
  have h2 : Ls.pos s - Ls'.pos (Ls'.site (Ls''.cell s'' + y) τ') =
      Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y := by
    rw [← h1]; abel
  rw [hp, hp', hp'', h1, h2, ← TIKR.apply_site hg, hf, Ls'.ty_site, h2, wE_swap]
  simp only [Complex.re_ofReal_mul]
  ring

lemma conv_entryR (X : Lie N) (hp : dS.pos = Ls.pos) (hp' : dS'.pos = Ls'.pos) (hp'' : dS''.pos = Ls''.pos)
    (hg : ∀ b, TIKR Ls' Ls'' (g b))
    (hf : ∀ a s s' γ δ, f a s s' γ δ = (Gf a (Ls.ty s) (Ls'.ty s') γ δ (Ls.pos s - Ls'.pos s')).re)
    (m : ℕ) (s : S) (s'' : S'')
    (hs : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ β τ', Summable fun y => cKerR Ls' Ls'' (g (m - e - a)) τ' (Ls''.ty s'') δ β y *
      ((((-1) ^ e * wE e (uY Ls' Ls'' τ' (Ls''.ty s'') y) (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y)
        : ℝ) : ℂ) * Gf a (Ls.ty s) τ' γ δ (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y)))
    (α β : LieIdx N) :
    Lib.Resolvent.conv X dS dS' dS'' f g m s s'' α β = (∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ,
      ∑ τ', (((adMat X ^ e) α γ : ℝ) : ℂ) * ∑' y, cKerR Ls' Ls'' (g (m - e - a)) τ' (Ls''.ty s'') δ β y *
        ((((-1) ^ e * wE e (uY Ls' Ls'' τ' (Ls''.ty s'') y)
          (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y) : ℝ) : ℂ) *
          Gf a (Ls.ty s) τ' γ δ (Ls.pos s - Ls''.pos s'' - uY Ls' Ls'' τ' (Ls''.ty s'') y))).re := by
  have key : ∀ e ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (m - e + 1), ∀ γ δ β, _ := fun e he a ha γ δ β =>
    conv_keyR hp hp' hp'' (hg (m - e - a)) a e s s'' γ δ β (fun s' => hf a s s' γ δ)
      (hs e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ β)
  have hT : ∀ α β, ∀ e ∈ Finset.range (m + 1), ∀ a ∈ Finset.range (m - e + 1), ∀ γ δ,
      Summable fun s' => (adMat X ^ e) α γ * (wE e (dS.pos s - dS'.pos s') (dS'.pos s' - dS''.pos s'') *
        (f a s s' γ δ * g (m - e - a) s' s'' δ β)) := fun α β e he a ha γ δ =>
    (key e he a ha γ δ β).1.mul_left _
  have hM : Summable fun s' => Lib.Resolvent.convTerm X dS dS' dS'' f g m s s' s'' := by
    refine Lib.Resolvent.summable_mat fun α β => ?_
    simp only [convTerm_apply]
    exact summable_sum fun e he => summable_sum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
      hT α β e he a ha γ δ
  rw [Lib.Resolvent.conv, mat_tsum_apply hM]
  simp only [convTerm_apply]
  rw [Summable.tsum_finsetSum fun e he => summable_sum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ =>
    hT α β e he a ha γ δ]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Summable.tsum_finsetSum fun a ha => summable_sum fun γ _ => summable_sum fun δ _ => hT α β e he a ha γ δ]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Summable.tsum_finsetSum fun γ _ => summable_sum fun δ _ => hT α β e he a ha γ δ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Summable.tsum_finsetSum fun δ _ => hT α β e he a ha γ δ]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [tsum_mul_left, (key e he a ha γ δ β).2, Finset.mul_sum]

lemma convE_neg (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hG : Good a σ L') {n : ℕ} (han : 0 < a + n + 4)
    {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom c u) {F : (Dir → ℝ) → ℂ} {s : ℂ}
    (hF : EqP L' F fun d => s * ext χ n σ d) (hL : ∀ d ∈ L, ∀ z, d - u z ∈ L') {e : ℕ} (he : e ≤ 2) :
    (∀ d ∈ L, Summable fun z => c z * ((((-1) ^ e * wE e (u z) (d - u z) : ℝ) : ℂ) * F (d - u z))) ∧
      EqP L (fun d => ∑' z, c z * ((((-1) ^ e * wE e (u z) (d - u z) : ℝ) : ℂ) * F (d - u z)))
        (fun d => s * ext χ (n + 2) (fun k => (-1) ^ e * Bsym e c u σ k) d) := by
  obtain ⟨h1, h2⟩ := convE hχ hG han hp hF hL he
  have ee : ∀ d z, c z * ((((-1) ^ e * wE e (u z) (d - u z) : ℝ) : ℂ) * F (d - u z)) =
      (-1) ^ e * (c z * ((wE e (u z) (d - u z) : ℂ) * F (d - u z))) := fun d z => by push_cast; ring
  refine ⟨fun d hd => ((h1 d hd).mul_left _).congr fun z => (ee d z).symm, ?_⟩
  refine (EqP.of_eq fun d _ => by rw [tsum_congr (ee d), tsum_mul_left]).trans
    ((h2.const_mul ((-1) ^ e)).trans (EqP.of_eq fun d _ => ?_))
  rw [ext_const_mul]
  ring

/-- The symbol of the mirror convolution. -/
def SSR (X : Lie N) (Ls' : LatSite S' T') (Ls'' : LatSite S'' T'') (g : ℕ → S' → S'' → LieEnd N)
    (σ : ℕ → T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ) (m : ℕ) (τ : T) (τ'' : T'') (α β : LieIdx N)
    (k : Dir → ℝ) : ℂ :=
  ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ, ∑ τ',
    (((adMat X ^ e) α γ : ℝ) : ℂ) * ((-1) ^ e *
      Bsym e (cKerR Ls' Ls'' (g (m - e - a)) τ' τ'' δ β) (uY Ls' Ls'' τ' τ'') (σ a τ τ' γ δ) k)

omit [DecidableEq T'] in
lemma HHR_eqP (hχ : IsCutoff χ) (X : Lie N) (hm : ∀ b ≤ 2, MomKR Ls' Ls'' (g b))
    {σ : ℕ → T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ} {a0 : ℤ} {n : ℕ} {sc : ℂ}
    (hG : ∀ b ≤ 2, ∀ τ τ' γ δ, Good a0 (σ b τ τ' γ δ) (coset Ls Ls' τ τ'))
    (hGf : ∀ b ≤ 2, ∀ τ τ' γ δ, EqP (coset Ls Ls' τ τ') (Gf b τ τ' γ δ) fun d => sc * ext χ n (σ b τ τ' γ δ) d)
    (han : 0 < a0 + n + 4) {m : ℕ} (hm2 : m ≤ 2) (τ : T) (τ'' : T'') (α β : LieIdx N) :
    (∀ d ∈ coset Ls Ls'' τ τ'', ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', Summable fun y =>
      cKerR Ls' Ls'' (g (m - e - a)) τ' τ'' δ β y * ((((-1) ^ e * wE e (uY Ls' Ls'' τ' τ'' y)
        (d - uY Ls' Ls'' τ' τ'' y) : ℝ) : ℂ) * Gf a τ τ' γ δ (d - uY Ls' Ls'' τ' τ'' y))) ∧
    EqP (coset Ls Ls'' τ τ'') (fun d => ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ,
      ∑ τ', (((adMat X ^ e) α γ : ℝ) : ℂ) * ∑' y, cKerR Ls' Ls'' (g (m - e - a)) τ' τ'' δ β y *
        ((((-1) ^ e * wE e (uY Ls' Ls'' τ' τ'' y) (d - uY Ls' Ls'' τ' τ'' y) : ℝ) : ℂ) *
          Gf a τ τ' γ δ (d - uY Ls' Ls'' τ' τ'' y)))
      (fun d => sc * ext χ (n + 2) (SSR X Ls' Ls'' g σ m τ τ'' α β) d) := by
  have hc : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', _ := fun e he a ha γ δ τ' =>
    convE_neg (L := coset Ls Ls'' τ τ'') hχ (hG a (by omega) τ τ' γ δ) han (hm (m - e - a) (by omega) τ' τ'' δ β)
      (hGf a (by omega) τ τ' γ δ) (fun d hd y => coset_subR Ls Ls' Ls'' τ' hd y) (e := e) (by omega)
  refine ⟨fun d hd e he a ha γ δ τ' => (hc e he a ha γ δ τ').1 d hd, ?_⟩
  have hB : ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', SymBd (a0 - 2) fun k => (((adMat X ^ e) α γ : ℝ) : ℂ) * ((-1) ^ e *
      Bsym e (cKerR Ls' Ls'' (g (m - e - a)) τ' τ'' δ β) (uY Ls' Ls'' τ' τ'') (σ a τ τ' γ δ) k) :=
    fun e he a ha γ δ τ' => ((symBd_Bsym (hG a (by omega) τ τ' γ δ) (hm (m - e - a) (by omega) τ' τ'' δ β)
      (by omega)).const_mul _).const_mul _
  have han' : 0 < a0 - 2 + ((n + 2 : ℕ) : ℤ) + 4 := by push_cast; omega
  refine (EqP.sum _ fun e he => EqP.sum _ fun a ha => EqP.sum _ fun γ _ => EqP.sum _ fun δ _ =>
    EqP.sum _ fun τ' _ => (hc e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ').2.const_mul _).trans
    (EqP.of_eq fun d _ => ?_)
  unfold SSR
  rw [ext_sum hχ _ (fun e he => SymBd.sum _ fun a ha => SymBd.sum _ fun γ _ => SymBd.sum _ fun δ _ =>
    SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [ext_sum hχ _ (fun a ha => SymBd.sum _ fun γ _ => SymBd.sum _ fun δ _ =>
    SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ext_sum hχ _ (fun γ _ => SymBd.sum _ fun δ _ =>
    SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [ext_sum hχ _ (fun δ _ => SymBd.sum _ fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ')
    han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [ext_sum hχ _ (fun τ' _ => hB e (mem_range_le he ha).1 a (mem_range_le he ha).2 γ δ τ') han', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  simp only [ext_const_mul]
  ring

end Right

end YMFlow.M3.Proofs.Kernels
