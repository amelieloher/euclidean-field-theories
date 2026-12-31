import YM.Shoot.Race

/-!
Quantitative descent at fixed block length on the native Wilson trial types.
The analytic hypothesis below tests only segments already inside their bands.
The trial with a new lowest level is constructed using the original advances clause.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS

open Set Function Lattice RG RG.Shoot

/-- Integrated inverse coupling and its first inverse approximation. -/
def D (q z : ℝ) : ℝ := z + q * Real.log z
def Y (q h : ℝ) : ℝ := h - q * Real.log h

namespace Fixed

variable {q x y d H C ε : ℝ}

lemma log_bound (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

lemma log_pair (hx : 0 < x) (hy : 0 < y)
    (hu : x ≤ 4*y) (hl : y ≤ 4*x) :
    |Real.log x - Real.log y| ≤ 3 := by
  have a := (log_bound hx hy).trans ((div_le_iff₀ hy).mpr (show x-y ≤ 3*y by linarith))
  have b := (log_bound hy hx).trans ((div_le_iff₀ hx).mpr (show y-x ≤ 3*x by linarith))
  exact abs_le.mpr ⟨by linarith, a⟩

lemma log_gap (hx : 0 < x) (hxy : x ≤ y) :
    |Real.log x - Real.log y - (x-y)/y| ≤ (y-x)^2/(x*y) := by
  have hy : 0 < y := hx.trans_le hxy
  rw [abs_of_nonpos (sub_nonpos.mpr (log_bound hx hy))]
  calc
    _ ≤ (y-x)/x + (x-y)/y := by linarith [log_bound hy hx]
    _ = _ := by field_simp; ring

/-- Extra budget in passing from the measured step to the integrated coordinate. -/
def loss (q d H ε : ℝ) : ℝ :=
  ε + |q| * (16 * (2*d)^2 / H^2 + (4*|q*d|/H + ε)*4/H)

lemma step (hd : 0 < d) (hh : 0 < H) (hx : H/4 ≤ x) (hy : H/4 ≤ y)
    (hε : 4*|q*d|/H + ε ≤ d/2)
    (h : |x - y + d - q*d/y| ≤ ε) :
    d/2 ≤ y-x ∧ y-x ≤ 2*d ∧ |D q x - D q y + d| ≤ loss q d H ε := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have hdiv : |q*d/y| ≤ 4*|q*d|/H := by
    rw [abs_div, abs_of_pos yp, div_le_div_iff₀ yp hh]
    nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg (q*d))]
  have h1 : |x-y+d| ≤ 4*|q*d|/H + ε := by
    simpa using (abs_add_le (q*d/y) (x-y+d-q*d/y)).trans (add_le_add hdiv h)
  obtain ⟨a,b⟩ := abs_le.mp (h1.trans hε)
  have lower : d/2 ≤ y-x := by linarith
  have upper : y-x ≤ 2*d := by linarith
  have hxy : x ≤ y := by linarith
  have hg : |Real.log x - Real.log y - (x-y)/y| ≤ 16*(2*d)^2/H^2 := by
    apply (log_gap xp hxy).trans
    have h2 : (y-x)^2 ≤ (2*d)^2 := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr hxy) upper 2
    rw [div_le_div_iff₀ (mul_pos xp yp) (sq_pos_of_pos hh)]
    have h3 : H^2 ≤ 16*(x*y) := by
      nlinarith [mul_le_mul hx hy (by linarith : 0 ≤ H/4) xp.le]
    nlinarith [mul_le_mul h2 h3 (sq_nonneg H) (sq_nonneg (2*d))]
  have h4 : |(x-y+d)/y| ≤ (4*|q*d|/H+ε)*4/H := by
    rw [abs_div, abs_of_pos yp, div_le_div_iff₀ yp hh]
    have hn := (abs_nonneg (x-y+d)).trans h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hh.le, mul_le_mul_of_nonneg_left hy hn]
  have h5 := (abs_add_le _ _).trans (add_le_add hg h4)
  have h6 := (abs_mul q _).le.trans (mul_le_mul_of_nonneg_left h5 (abs_nonneg q))
  apply And.intro lower (And.intro upper ?_)
  unfold D loss
  rw [show x+q*Real.log x-(y+q*Real.log y)+d =
    x-y+d-q*d/y + q*(Real.log x-Real.log y-(x-y)/y+(x-y+d)/y) by ring]
  exact (abs_add_le _ _).trans (add_le_add h h6)

lemma compare (hc : 0 ≤ C) (hq : |q| ≤ C) (hh : 1 ≤ H)
    (hx : H/4 ≤ x) (hu : x ≤ 4*H) (h : |D q x-H| ≤ 10*C) :
    |x - Y q H| ≤ 13*C := by
  have hp : 0 < H := by linarith
  have hl := log_pair (by linarith : 0 < x) hp hu (by linarith)
  have h1 : |q * (Real.log x - Real.log H)| ≤ C * 3 := by
    rw [abs_mul]
    exact mul_le_mul hq hl (abs_nonneg _) hc
  unfold D at h
  unfold Y
  rw [show x - (H-q*Real.log H) = x+q*Real.log x-H - q*(Real.log x-Real.log H) by ring]
  exact (abs_sub _ _).trans ((add_le_add h h1).trans (by linarith))

variable {G : Gauge} {a : Levels G} {R : Recipe a}
variable {p N m : ℕ} {β W : ℝ} {e E : ℕ → ℝ}

abbrev Ht (a : Levels G) (i : ℕ) := a.clock.hatBeta i
abbrev Reading (a : Levels G) (p : ℕ) :=
  ∀ i, Rep G (a.S.side i p) → ℝ
variable {Z : Reading a p}

/-- All size conditions concern the numerical schedule. The last three
hypotheses are the analytic inputs, required only on admissible segments.
In the notation of the draft, q = b*/d, W = C_W, and E is an upper tail
budget with increments paying for the summable errors and the initial layer. -/
structure Controls (R : Recipe a) (Z : Reading a p) (m N : ℕ)
    (q d W C : ℝ) (e E : ℕ → ℝ) : Prop where
  pos : 0 < d
  major : d ≤ C
  coeff : |q| ≤ C
  wilson : |W| ≤ C
  uniform i : m ≤ i → i ≤ N → E i ≤ C
  high i : m ≤ i → i ≤ N → 1 ≤ Ht a i ∧
    100 * C + 10 * |q * Real.log (Ht a i)| ≤ Ht a i
  factor i : m ≤ i → i < N → G.slopeConstant * Real.log (a.S.block i).val = d
  rough i : m ≤ i → i < N → (a.params (i+1)).drift ≤ d
  cost i : m ≤ i → i < N → 4*|q*d|/Ht a i + e i ≤ d/2 ∧
    loss q d (Ht a i) (e i) + E (i+1) ≤ E i
  close k (T : Trail a p) : m ≤ k → Competes R p N k T →
    ∀ i, k ≤ i → i ≤ N → |Z i (T i) - (T i).beta| ≤ C
  top k (T : Trail a p) : m ≤ k → Competes R p N k T → k ≤ N →
    |D q (Z N (T N)) - D q (T N).beta - W| ≤ E N
  measured k (T : Trail a p) : m ≤ k → Competes R p N k T →
    ∀ i, k ≤ i → i < N →
      |Z i (T i) - Z (i+1) (T (i+1)) + d - q*d/Z (i+1) (T (i+1))| ≤ e i

variable {k i : ℕ} {T : Trail a p}

lemma scale (u : Controls R Z m N q d W C e E) (hi : m ≤ i) (hj : i < N) :
    Ht a (i+1) = Ht a i + d := by
  unfold Ht Calendar.hatBeta
  rw [Schedule.scale_succ, mul_add, add_assoc, u.factor i hi hj]

lemma size (u : Controls R Z m N q d W C e E) (hk : m ≤ k)
    (h : Competes R p N k T) (hi : k ≤ i) (hj : i ≤ N) :
    Ht a i/4 ≤ Z i (T i) ∧ Z i (T i) ≤ 4 * Ht a i := by
  have hh := u.high i (le_trans hk hi) hj
  have hb : Ht a i/2 ≤ (T i).beta ∧ (T i).beta ≤ 2*Ht a i := (h.prices i hi hj).2
  have hv := abs_le.mp (u.close k T hk h i hi hj)
  constructor <;> linarith [abs_nonneg (q * Real.log (Ht a i))]

lemma integrated (u : Controls R Z m N q d W C e E) (hk : m ≤ k)
    (h : Competes R p N k T) (hi : k ≤ i) (hj : i ≤ N) :
    |D q (Z i (T i)) - D q (T N).beta - W + (Ht a N - Ht a i)| ≤ E i := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [sub_self, add_zero]
    exact u.top k T hk h hi
  | of_succ j hj ih =>
    have hm := le_trans hk hi
    have hh := (u.high j hm hj.le).1
    have hs := scale u hm hj
    have hz := (size u hk h (Nat.le_succ_of_le hi) hj).1
    have hc := u.cost j hm hj
    have hd := u.pos
    have st := (step hd (by linarith : 0 < Ht a j)
      (size u hk h hi hj.le).1 (by linarith : Ht a j/4 ≤ Z (j+1) (T (j+1)))
      hc.1 (u.measured k T hk h j hi hj)).2.2
    have hb := ((abs_add_le _ _).trans (add_le_add st (ih (Nat.le_succ_of_le hi)))).trans hc.2
    rw [hs] at hb
    exact abs_le.mpr (by obtain ⟨hl,hu⟩ := abs_le.mp hb; constructor <;> linarith)

lemma on_band (u : Controls R Z m N q d W C e E) (hm : m ≤ N)
    (input : |β - Y q (Ht a N)| ≤ 2*d) :
    β ∈ band a N ∧ |D q β - Ht a N| ≤ 5*C := by
  have hh := u.high N hm le_rfl
  have hc := u.pos.trans_le u.major
  have he := abs_le.mp input
  unfold Y at he
  have hl := abs_le.mp (le_refl |q * Real.log (Ht a N)|)
  have ht := u.major
  have hb : Ht a N/2 ≤ β ∧ β ≤ 2*Ht a N := by constructor <;> linarith
  refine ⟨hb, ?_⟩
  have hp := log_pair (by linarith : 0 < β) (by linarith : 0 < Ht a N)
    (by linarith) (by linarith)
  have hq : |q*(Real.log β - Real.log (Ht a N))| ≤ C*3 := by
    rw [abs_mul]
    exact mul_le_mul u.coeff hp (abs_nonneg _) hc.le
  unfold D
  rw [show β+q*Real.log β-Ht a N =
    β-Y q (Ht a N)+q*(Real.log β-Real.log (Ht a N)) by unfold Y; ring]
  exact (abs_add_le _ _).trans ((add_le_add input hq).trans (by linarith))

lemma profile (u : Controls R Z m N q d W C e E) (hk : m ≤ k)
    (h : Competes R p N k T) (input : |(T N).beta - Y q (Ht a N)| ≤ 2*d)
    (hi : k ≤ i) (hj : i ≤ N) : |Z i (T i) - Y q (Ht a i)| ≤ 13*C := by
  have hh := u.high i (hk.trans hi) hj
  have ht := (on_band u (hk.trans (hi.trans hj)) input).2
  have hc := u.pos.trans_le u.major
  have he := integrated u hk h hi hj
  have hu := u.uniform i (hk.trans hi) hj
  obtain ⟨hl,hr⟩ := size u hk h hi hj
  apply compare hc.le u.coeff hh.1 hl hr
  have hw := abs_le.mp u.wilson
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp ht, abs_le.mp he])

/-- The key domain check is on an actual new representation, before any use of
the accurate analytic step at its level. -/
lemma next_band (u : Controls R Z m N q d W C e E) (hi : m ≤ i) (hj : i < N)
    (h : Competes R p N (i+1) T) (input : |(T N).beta-Y q (Ht a N)| ≤ 2*d)
    {t : Rep G (a.S.side i p)} (relay : R.Relays N i p t (T (i+1))) :
    t.beta ∈ band a i := by
  have hp := profile u (Nat.le_succ_of_le hi) h input le_rfl hj
  have hc := u.close _ T (Nat.le_succ_of_le hi) h _ le_rfl hj
  have hr := relay.drift.trans (u.rough i hi hj)
  rw [u.factor i hi hj] at hr
  have hh := u.high i hi hj.le
  have hh' := u.high (i+1) (Nat.le_succ_of_le hi) hj
  have hl := abs_le.mp (le_refl |q * Real.log (Ht a (i+1))|)
  have ht := u.major
  have hd := u.pos
  have hs := scale u hi hj
  unfold Y at hp
  change Ht a i/2 ≤ t.beta ∧ t.beta ≤ 2*Ht a i
  constructor <;> linarith [abs_le.mp hp, abs_le.mp hc, abs_le.mp hr,
    abs_nonneg (q * Real.log (Ht a i))]

lemma realize (ready : ∀ n p, R.Issues n p) (u : Controls R Z m N q d W C e E)
    (hm : m ≤ N) (input : |β - Y q (Ht a N)| ≤ 2*d) :
    ∃ T : Trail a p, Competes R p N m T ∧ (T N).beta = β := by
  classical
  have hs := (on_band u hm input).1
  have cut : Icc β β ⊆ band a N := by simpa using hs
  obtain ⟨Q,hQ,hinit⟩ := (ready N p).initial
  let pad : Trail a p := fun i => (ready i p).initial.choose β
  have build (j : ℕ) (hj : j ≤ N) (hmj : m ≤ j) :
      ∃ T : ℝ → Trail a p, Curve (a.budget j) (fun x => T x j) (Icc β β) ∧
        ∀ x ∈ Icc β β, Competes R p N j (T x) ∧ (T x N).beta = β := by
    induction hj using Nat.decreasingInduction with
    | self =>
      let T := fun x => update pad N (Q x)
      have hT (x) : T x N = Q x := update_self ..
      refine ⟨T, ?_, ?_⟩
      · simp only [hT]; exact hQ.mono cut
      intro x hx
      obtain rfl : x = β := le_antisymm hx.2 hx.1
      obtain ⟨e0,hl,hst⟩ := hinit _ hs
      refine ⟨⟨?_, by rw [hT]; exact hst, ?_⟩, by rw [hT, e0]⟩
      · intro i hi hj
        rw [Nat.le_antisymm hj hi, hT]
        exact ⟨hl, by rw [e0]; exact hs⟩
      · intro i hi hj
        omega
    | of_succ i hi ih =>
      obtain ⟨F,hF,hpath⟩ := ih (by omega)
      obtain ⟨T,hT,hrel⟩ := (ready N p).advances i hi β β le_rfl
        (fun x => F x (i+1)) hF (fun x hx => (hpath x hx).1.prices _ le_rfl hi)
      let V := fun x => update (F x) i (T x)
      have head (x) : V x i = T x := update_self ..
      have tail (x) (j : ℕ) (hj : i < j) : V x j = F x j :=
        update_of_ne (Nat.ne_of_gt hj) ..
      refine ⟨V, ?_, ?_⟩
      · simp only [head]; exact hT
      intro x hx
      obtain ⟨hl,hr⟩ := hrel x hx
      obtain ⟨hC,he⟩ := hpath x hx
      have valid := next_band u hmj hi hC (by rw [he]; exact input) hr
      refine ⟨⟨?_, by rw [tail x N hi]; exact hC.fromTop, ?_⟩, by rw [tail x N hi, he]⟩
      · intro j hij hj
        rcases eq_or_lt_of_le hij with rfl|hij
        · rw [head]
          exact ⟨hl, valid⟩
        rw [tail x j hij]
        exact hC.prices _ hij hj
      · intro j hij hj
        rcases eq_or_lt_of_le hij with rfl|hij
        · rw [head, tail x _ (Nat.lt_succ_self _)]
          exact hr
        rw [tail x j hij, tail x (j+1) (by omega)]
        exact hC.persists _ hij hj
  obtain ⟨T,_,ht⟩ := build m hm le_rfl
  exact ⟨T β, ht β (left_mem_Icc.mpr le_rfl)⟩

lemma slope (u : Controls R Z m N q d W C e E) (h : Competes R p N m T)
    (hi : m ≤ i) (hj : i < N) :
    d/2 ≤ Z (i+1) (T (i+1)) - Z i (T i) ∧ Z (i+1) (T (i+1)) - Z i (T i) ≤ 2*d := by
  have hh := (u.high i hi hj.le).1
  have hs := scale u hi hj
  have hz := (size u le_rfl h (Nat.le_succ_of_le hi) hj).1
  have hd := u.pos
  have st := step hd (by linarith : 0 < Ht a i)
    (size u le_rfl h hi hj.le).1 (by linarith : Ht a i/4 ≤ Z (i+1) (T (i+1)))
    (u.cost i hi hj).1 (u.measured m T le_rfl h i hi hj)
  exact ⟨st.1, st.2.1⟩

lemma length (u : Controls R Z m N q d W C e E) (hi : m ≤ i) (hj : i ≤ N) :
    Ht a N - Ht a i = ((N-i:ℕ):ℝ)*d := by
  induction hj using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih =>
    have h := ih (Nat.le_succ_of_le hi)
    rw [scale u hi hj] at h
    rw [show N-j = N-(j+1)+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

lemma crosses (u : Controls R Z m N q d W C e E) (h : Competes R p N m T)
    (hm : m ≤ N) {z : ℝ} (bottom : Z m (T m) ≤ z) (top : z < Z N (T N)) :
    ∃ i, m ≤ i ∧ i < N ∧ Z i (T i) ≤ z ∧
      (∀ j, i < j → j ≤ N → z < Z j (T j)) ∧
      |((N-i:ℕ):ℝ)*d - (D q (T N).beta - D q z + W)| ≤ E i + 2*d + 3*C := by
  classical
  have exists_above : ∃ j, m ≤ j ∧ z < Z j (T j) := ⟨N,hm,top⟩
  let j := Nat.find exists_above
  have hj : j ≤ N := Nat.find_min' exists_above ⟨hm,top⟩
  obtain ⟨hmj,hz⟩ : m ≤ j ∧ z < Z j (T j) := Nat.find_spec exists_above
  have hjm : m < j := hmj.lt_of_ne (by intro h0; rw [← h0] at hz; linarith)
  let i := j-1
  have eq : j = i+1 := by unfold i; omega
  have hi : m ≤ i := by omega
  have hiN : i < N := by omega
  have hz0 : Z i (T i) ≤ z :=
    le_of_not_gt fun h0 => Nat.find_min exists_above (show i < j by omega) ⟨hi,h0⟩
  have hd := u.pos
  rw [eq] at hz
  refine ⟨i,hi,hiN,hz0,?_,?_⟩
  · intro l hl hn
    induction l, hl using Nat.le_induction with
    | base => exact hz
    | succ l hl ih =>
      have h0 := (slope u h (by omega : m ≤ l) hn).1
      linarith [ih (Nat.le_of_succ_le hn)]
  have hs := (slope u h hi hiN).2
  have hu := (size u le_rfl h hi hiN.le).1
  have hh := u.high i hi hiN.le
  have ht := u.major
  have hc := hd.trans_le ht
  have hl := log_pair (by linarith : 0 < z) (by linarith : 0 < Z i (T i))
    (by linarith [abs_nonneg (q * Real.log (Ht a i))]) (by linarith)
  have he : |q*(Real.log z - Real.log (Z i (T i)))| ≤ C*3 := by
    rw [abs_mul]
    exact mul_le_mul u.coeff hl (abs_nonneg _) hc.le
  have hD := integrated u le_rfl h hi hiN.le
  rw [length u hi hiN.le] at hD
  unfold D at *
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp he, abs_le.mp hD]

end Fixed

open Fixed

/-- Starting with the specified real bare parameter, construct a legal Wilson
trial down to m and bound the log scale of every weak first crossing. -/
theorem run_to_weak {G : Gauge} {a : Levels G} {R : Recipe a}
    {p m N : ℕ} {Z : Reading a p} {β q d W C : ℝ} {e E : ℕ → ℝ}
    (ready : ∀ n p, R.Issues n p) (u : Controls R Z m N q d W C e E)
    (hm : m ≤ N) (input : |β - Y q (Ht a N)| ≤ 2*d) :
    ∃ T : Trail a p, Competes R p N m T ∧ (T N).beta = β ∧
      (∀ i, m ≤ i → i ≤ N → |Z i (T i) - Y q (Ht a i)| ≤ 13*C ∧
        |D q (Z i (T i)) - D q β - W + ((N-i:ℕ):ℝ)*d| ≤ E i) ∧
      (∀ z, Y q (Ht a m) + 13*C ≤ z → z < Z N (T N) →
        ∃ i, m ≤ i ∧ i < N ∧ Z i (T i) ≤ z ∧
          (∀ j, i < j → j ≤ N → z < Z j (T j)) ∧
          |((N-i:ℕ):ℝ)*d - (D q β - D q z + W)| ≤ E i + 2*d + 3*C) := by
  obtain ⟨T,h,ht⟩ := realize ready u hm input
  have hp {i : ℕ} (hi : m ≤ i) (hj : i ≤ N) := profile u le_rfl h (by rw [ht]; exact input) hi hj
  refine ⟨T,h,ht,?_,?_⟩
  · intro i hi hj
    have hu := integrated u le_rfl h hi hj
    rw [ht, Fixed.length u hi hj] at hu
    exact ⟨hp hi hj, hu⟩
  · intro z hz htop
    rw [← ht]
    exact crosses u h hm (by linarith [abs_le.mp (hp le_rfl hm)]) htop

#print axioms run_to_weak

/-- Analytic data on a family of arbitrarily long finite prefixes. No
compatibility of the choices after the prefix is required. -/
structure WeakFamily (G : Gauge) (m M : ℕ) (h q d W C : ℝ) where
  levels : ℕ → Levels G
  R : ∀ N, Recipe (levels N)
  Z : ∀ N p, Reading (levels N) p
  e : ℕ → ℕ → ℝ
  E : ℕ → ℕ → ℝ
  ready N : ∀ n p, (R N).Issues n p
  scale N i : i ≤ N → Ht (levels N) i = h + i*d
  periods N p : ((levels N).S.period p).val = 4*(M+p+1)
  controls N p : m ≤ N → Controls (R N) (Z N p) m N q d W C (e N) (E N)

namespace WeakFamily

variable {G : Gauge} {m M : ℕ} {h q d W C : ℝ}
variable (F : WeakFamily G m M h q d W C)

include F in
lemma cell {β : ℝ} (hb : Y q (h+m*d) < β) :
    ∃ N : ℕ, m ≤ N ∧ (∀ i : ℕ, m ≤ i → i < N → Y q (h+i*d) < β) ∧
      β ≤ Y q (h+N*d) ∧ |β-Y q (h+N*d)| ≤ 2*d := by
  classical
  have hd := (F.controls m 0 le_rfl).pos
  have high (i : ℕ) (hi : m ≤ i) :
      1 ≤ h+i*d ∧ 100*C+10*|q*Real.log (h+i*d)| ≤ h+i*d := by
    have hu := (F.controls i 0 hi).high i hi le_rfl
    rwa [F.scale i i le_rfl] at hu
  have hc := (F.controls m 0 le_rfl).major
  have ex : ∃ i : ℕ, m ≤ i ∧ β ≤ Y q (h+i*d) := by
    obtain ⟨j,hj⟩ := exists_nat_gt (max (m:ℝ) ((2*|β|-h)/d))
    have hm : m ≤ j := by
      exact_mod_cast (le_max_left ..).trans hj.le
    have he := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right ..) hj)
    have h1 := (high j hm).2
    refine ⟨j,hm,?_⟩
    unfold Y
    linarith [abs_nonneg β, le_abs_self β, le_abs_self (q*Real.log (h+j*d))]
  let N := Nat.find ex
  obtain ⟨hm,hN⟩ : m ≤ N ∧ β ≤ Y q (h+N*d) := Nat.find_spec ex
  have hmN : m < N := hm.lt_of_ne (by intro eq; rw [← eq] at hN; linarith)
  have least (i : ℕ) (hi : m ≤ i) (hj : i < N) : Y q (h+i*d) < β :=
    lt_of_not_ge fun w => Nat.find_min ex hj ⟨hi,w⟩
  refine ⟨N,hm,least,hN,?_⟩
  let i := N-1
  have hi : m ≤ i := by unfold i; omega
  have hs : N = i+1 := by unfold i; omega
  have hb' := least i hi (by omega)
  have hh := high i hi
  have hx : 0 < h+i*d := by linarith
  have hy : 0 < h+N*d := by linarith [(high N hm).1]
  have he : h+N*d = h+i*d+d := by rw [hs, Nat.cast_add, Nat.cast_one]; ring
  have hq : |q| ≤ h+i*d := by
    linarith [(F.controls m 0 le_rfl).coeff, abs_nonneg (q * Real.log (h+i*d))]
  have hl : |q*(Real.log (h+N*d)-Real.log (h+i*d))| ≤ d := by
    have hln := sub_nonneg.mpr (Real.log_le_log hx (by linarith : h+i*d ≤ h+N*d))
    rw [abs_mul, abs_of_nonneg hln]
    calc
      _ ≤ (h+i*d)*((h+N*d-(h+i*d))/(h+i*d)) :=
        mul_le_mul hq (Fixed.log_bound hy hx) hln hx.le
      _ = d := by rw [mul_div_cancel₀ _ hx.ne']; linarith
  unfold Y at *
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hl]

end WeakFamily

/-- Select the number of steps before the choice of period, for every
sufficiently large real input. All constants are uniform in that choice. -/
theorem prescribed_weak {G : Gauge} {m M : ℕ} {h q d W C : ℝ}
    (F : WeakFamily G m M h q d W C) {β : ℝ} (hb : Y q (h+m*d) < β) :
    ∃ N : ℕ, m ≤ N ∧ (∀ i : ℕ, m ≤ i → i < N → Y q (h+i*d) < β) ∧
      β ≤ Y q (h+N*d) ∧ ∀ p : ℕ, ((F.levels N).S.period p).val = 4*(M+p+1) ∧
        ∃ T : Trail (F.levels N) p, Competes (F.R N) p N m T ∧ (T N).beta = β ∧
          (∀ i, m ≤ i → i ≤ N → |F.Z N p i (T i) - Y q (h+i*d)| ≤ 13*C ∧
            |D q (F.Z N p i (T i)) - D q β - W + ((N-i:ℕ):ℝ)*d| ≤ F.E N i) ∧
          (∀ z, Y q (h+m*d) + 13*C ≤ z → z < F.Z N p N (T N) →
            ∃ i, m ≤ i ∧ i < N ∧ F.Z N p i (T i) ≤ z ∧
              (∀ j, i < j → j ≤ N → z < F.Z N p j (T j)) ∧
              |((N-i:ℕ):ℝ)*d - (D q β - D q z + W)| ≤ F.E N i + 2*d + 3*C) := by
  obtain ⟨N,hm,least,above,input⟩ := F.cell hb
  refine ⟨N,hm,least,above,fun p => ⟨F.periods N p,?_⟩⟩
  rw [← F.scale N N le_rfl] at input
  obtain ⟨T,ht,he,hp,hz⟩ := run_to_weak (F.ready N) (F.controls N p hm) hm input
  refine ⟨T,ht,he,?_,?_⟩
  · intro i hi hj
    rw [← F.scale N i hj]
    exact hp i hi hj
  · rw [← F.scale N m hm]
    exact hz

#print axioms prescribed_weak

end YM.HS
