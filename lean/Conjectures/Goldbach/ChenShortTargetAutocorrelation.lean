import Conjectures.Goldbach.AnalyticLargeSieve

namespace Conjectures.Goldbach.ChenShortLag
open Finset AnalyticLargeSieve_aux

/-- The additive Fourier sum of the restriction to a finite set. -/
noncomputable def blockFourier (I : Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ I, f n * Ex (θ*n)


/-- The coefficient at the signed displacement d, aggregated over all blocks. -/
noncomputable def chenBlockLag {ι : Type*} (K : Finset ι) (B : ι→Finset ℕ) (f : ℕ→ℂ) (d : ℤ) : ℂ :=
  ∑k∈K,∑p∈(B k ×ˢ B k).filter (fun p=> (p.1:ℤ)-p.2=d), f p.1*(starRingEnd ℂ) (f p.2)

/-- Exact common-frequency autocorrelation expansion for any finite family of blocks. -/
theorem chen_block_fourier_lag_identity {ι : Type*} (K : Finset ι) (B : ι→Finset ℕ) (D : Finset ℤ)
    (hD : ∀k∈K,∀i∈B k,∀j∈B k,(i:ℤ)-j∈D) (f : ℕ→ℂ) (θ : ℝ) :
    ((∑k∈K,‖blockFourier (B k) f θ‖^2 : ℝ):ℂ)=∑d∈D,Ex (θ*d)*chenBlockLag K B f d := by
  classical
  let lag (p : ℕ×ℕ) : ℤ := (p.1:ℤ)-p.2
  let c (p : ℕ×ℕ) : ℂ := f p.1*(starRingEnd ℂ) (f p.2)
  have hper (k : ι) (hk : k∈K) : ((‖blockFourier (B k) f θ‖^2:ℝ):ℂ)=
      ∑d∈D,Ex (θ*d)*∑p∈(B k ×ˢ B k).filter (fun p=>lag p=d),c p := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,blockFourier,map_sum,sum_mul_sum]
    calc
      _ = ∑p∈B k ×ˢ B k, Ex (θ*(lag p:ℝ))*c p := by
        conv_rhs => rw [sum_product,sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _
        simp only [lag,c,map_mul,Ex_conj,Int.cast_sub,Int.cast_natCast]
        rw [show θ*((i:ℝ)-j)= -(θ*j)+θ*i by ring,Ex_add]
        ring
      _ = ∑d∈D,∑p∈(B k ×ˢ B k).filter (fun p=>lag p=d),Ex (θ*(lag p:ℝ))*c p :=
        (sum_fiberwise_of_maps_to (fun p hp=>hD k hk p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2) _).symm
      _ = _ := by
        apply sum_congr rfl
        intro d _
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
  rw [Complex.ofReal_sum,sum_congr rfl hper,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [chenBlockLag,mul_sum]

/-- The triangle inequality is applied only after the sums over blocks at each displacement. -/
theorem chen_block_fourier_lag_bound {ι : Type*} (K : Finset ι) (B : ι→Finset ℕ) (D : Finset ℤ)
    (hD : ∀k∈K,∀i∈B k,∀j∈B k,(i:ℤ)-j∈D) (f : ℕ→ℂ) (θ : ℝ) :
    (∑k∈K,‖blockFourier (B k) f θ‖^2)≤∑d∈D,‖chenBlockLag K B f d‖ := by
  have h := congrArg norm (chen_block_fourier_lag_identity K B D hD f θ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun k _=>sq_nonneg _))] at h
  exact h.le.trans ((norm_sum_le ..).trans_eq (by simp only [Complex.norm_mul,norm_Ex,one_mul]))

/-- For one signed displacement both coordinate projections of its pairs are injective. -/
theorem chen_block_lag_le_input_energy {ι : Type*} (K : Finset ι) (B : ι→Finset ℕ) (f : ℕ→ℂ) (d : ℤ) :
    ‖chenBlockLag K B f d‖≤∑k∈K,∑i∈B k,‖f i‖^2 := by
  classical
  unfold chenBlockLag
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro k _
  let T := (B k ×ˢ B k).filter (fun p=> (p.1:ℤ)-p.2=d)
  have hfst : Set.InjOn (fun p : ℕ×ℕ=>p.1) (T : Set (ℕ×ℕ)) := by
    intro a ha b hb he
    have hh := (mem_filter.mp ha).2
    have hi := (mem_filter.mp hb).2
    apply Prod.ext he
    change a.1=b.1 at he
    omega
  have hsnd : Set.InjOn (fun p : ℕ×ℕ=>p.2) (T : Set (ℕ×ℕ)) := by
    intro a ha b hb he
    have hh := (mem_filter.mp ha).2
    have hi := (mem_filter.mp hb).2
    apply Prod.ext _ he
    change a.2=b.2 at he
    omega
  have hpush (p : ℕ×ℕ→ℕ) (hi : Set.InjOn p (T : Set (ℕ×ℕ))) (hm : ∀a∈T,p a∈B k) :
      (∑a∈T,‖f (p a)‖^2)≤∑n∈B k,‖f n‖^2 := by
    rw [←sum_image (f:=fun n=>‖f n‖^2) hi]
    exact sum_le_sum_of_subset_of_nonneg (by rintro _ h;obtain ⟨a,ha,rfl⟩ := mem_image.mp h;exact hm a ha) (fun _ _ _=>sq_nonneg _)
  have h₁ := hpush Prod.fst hfst (fun a ha=>(mem_product.mp (mem_filter.mp ha).1).1)
  have h₂ := hpush Prod.snd hsnd (fun a ha=>(mem_product.mp (mem_filter.mp ha).1).2)
  have hpt (a : ℕ×ℕ) (_ : a∈T) : 2*‖f a.1*(starRingEnd ℂ) (f a.2)‖≤‖f a.1‖^2+‖f a.2‖^2 := by
    rw [Complex.norm_mul,Complex.norm_conj]
    nlinarith only [sq_nonneg (‖f a.1‖-‖f a.2‖)]
  have h := sum_le_sum hpt
  rw [←mul_sum,sum_add_distrib] at h
  change ‖∑a∈T,f a.1*(starRingEnd ℂ) (f a.2)‖≤_
  apply (norm_sum_le ..).trans
  linarith only [h,h₁,h₂]

private theorem chen_block_signed_width {ι : Type*} {K : Finset ι} {B : ι→Finset ℕ} {H : ℕ}
    (a : ι→ℕ) (hwidth : ∀k∈K,∀n∈B k,a k≤n ∧ n<a k+H)
    {k : ι} (hk : k∈K) {i j : ℕ} (hi : i∈B k) (hj : j∈B k) :
    (i:ℤ)-j∈Ioo (-(H:ℤ)) (H:ℤ) := by
  obtain ⟨hi₁,hi₂⟩ := hwidth k hk i hi
  obtain ⟨hj₁,hj₂⟩ := hwidth k hk j hj
  exact mem_Ioo.mpr ⟨by omega,by omega⟩

theorem chen_block_lag_outside_width {ι : Type*} (K : Finset ι) (B : ι→Finset ℕ) (H : ℕ) (a : ι→ℕ)
    (hwidth : ∀k∈K,∀n∈B k,a k≤n ∧ n<a k+H) (f : ℕ→ℂ) {d : ℤ} (hd : (H:ℤ)≤|d|) :
    chenBlockLag K B f d=0 := by
  classical
  apply sum_eq_zero
  intro k hk
  apply sum_eq_zero
  intro p hp
  obtain ⟨h,he⟩ := mem_filter.mp hp
  have hi := chen_block_signed_width a hwidth hk (mem_product.mp h).1 (mem_product.mp h).2
  rw [he] at hi
  exact (not_lt_of_ge hd (abs_lt.mpr (mem_Ioo.mp hi))).elim

/-- Only the cross-block correlations at D < |d| < H need further estimates. -/
theorem chen_block_fourier_middle_lags {ι : Type*} (K : Finset ι) (B : ι→Finset ℕ) (H D : ℕ) (a : ι→ℕ)
    (hwidth : ∀k∈K,∀n∈B k,a k≤n ∧ n<a k+H) (f : ℕ→ℂ) (θ : ℝ) :
    (∑k∈K,‖blockFourier (B k) f θ‖^2)≤(2*(D:ℝ)+1)*(∑k∈K,∑n∈B k,‖f n‖^2)+
      ∑d∈(Ioo (-(H:ℤ)) (H:ℤ)).filter (fun d=>(D:ℤ) < |d|),‖chenBlockLag K B f d‖ := by
  classical
  let V := Ioo (-(H:ℤ)) (H:ℤ)
  let M := ∑k∈K,∑n∈B k,‖f n‖^2
  have hM : 0≤M := sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
  have he := chen_block_fourier_lag_bound K B V (fun _ hk _ hi _ hj=>chen_block_signed_width a hwidth hk hi hj) f θ
  have hsub : V.filter (fun d=>(|d|:ℤ)≤D)⊆Icc (-(D:ℤ)) (D:ℤ) := by
    intro d hd
    exact mem_Icc.mpr (abs_le.mp (mem_filter.mp hd).2)
  have hc : ((Icc (-(D:ℤ)) (D:ℤ)).card)=2*D+1 := by rw [Int.card_Icc];omega
  have hcard : (((V.filter (fun d=>|d|≤(D:ℤ))).card:ℕ):ℝ)≤2*(D:ℝ)+1 := by
    exact_mod_cast ((card_le_card hsub).trans_eq hc)
  have hlow := sum_le_sum (s:=V.filter (fun d=>|d|≤(D:ℤ))) (fun d _=>chen_block_lag_le_input_energy K B f d)
  change (∑d∈V.filter (fun d=>|d|≤(D:ℤ)),‖chenBlockLag K B f d‖)≤∑_d∈V.filter (fun d=>|d|≤(D:ℤ)),M at hlow
  rw [sum_const,nsmul_eq_mul] at hlow
  have hs := sum_filter_add_sum_filter_not V (fun d=>|d|≤(D:ℤ)) (fun d=>‖chenBlockLag K B f d‖)
  simp only [not_le] at hs
  rw [←hs] at he
  exact he.trans (add_le_add (hlow.trans (mul_le_mul_of_nonneg_right hcard hM)) le_rfl)

/-- Summing over all sliding blocks gives the triangular lag multiplier exactly,
including the two endpoints of the support and the case |d| ≥ B. -/
theorem chen_all_sliding_block_lag (N B : ℕ) (I : Finset ℕ) (hI : I⊆Icc 0 N) (f : ℕ→ℂ) (d : ℤ) :
    let A := fun j : ℕ=>I.filter (fun n=>n≤j ∧ j<n+B)
    chenBlockLag (range (N+B)) A f d=((B-d.natAbs:ℕ):ℂ)*chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d := by
  classical
  intro A
  let T := (I×ˢI).filter (fun p=>(p.1:ℤ)-p.2=d)
  let c (p : ℕ×ℕ) := f p.1*(starRingEnd ℂ) (f p.2)
  let W (j : ℕ) (p : ℕ×ℕ) := (p.1≤j ∧ j<p.1+B) ∧ (p.2≤j ∧ j<p.2+B)
  have hrow (j : ℕ) (_ : j∈range (N+B)) :
      (∑p∈(A j×ˢA j).filter (fun p=>(p.1:ℤ)-p.2=d),c p)=(∑p∈T,if W j p then c p else 0) := by
    rw [←sum_filter]
    apply sum_congr _ (fun _ _=>rfl)
    ext p
    simp only [A,T,W,mem_filter,mem_product]
    tauto
  have hcol (p : ℕ×ℕ) (hp : p∈T) :
      (∑j∈range (N+B),if W j p then c p else 0)=((B-d.natAbs:ℕ):ℂ)*c p := by
    obtain ⟨hpI,hpd⟩ := mem_filter.mp hp
    have hi := (mem_Icc.mp (hI (mem_product.mp hpI).1)).2
    have hj := (mem_Icc.mp (hI (mem_product.mp hpI).2)).2
    have hs : (range (N+B)).filter (fun j=>W j p)=Ico (max p.1 p.2) (min p.1 p.2+B) := by
      ext j
      simp only [mem_filter,mem_range,W,mem_Ico,max_le_iff]
      omega
    rw [←sum_filter,hs,sum_const,nsmul_eq_mul,Nat.card_Ico]
    have hn : min p.1 p.2+B-max p.1 p.2=B-d.natAbs := by
      have hh := Int.natCast_natAbs d
      by_cases h : 0≤d
      · rw [abs_of_nonneg h] at hh;omega
      · rw [abs_of_neg (lt_of_not_ge h)] at hh;omega
    rw [hn]
  change (∑j∈range (N+B),∑p∈(A j×ˢA j).filter (fun p=>(p.1:ℤ)-p.2=d),c p)=
    ((B-d.natAbs:ℕ):ℂ)*(∑_k∈({0}:Finset ℕ),∑p∈T,c p)
  rw [sum_singleton,sum_congr rfl hrow,sum_comm,mul_sum]
  exact sum_congr rfl hcol

/-- The middle and large lags in the common-frequency sliding-window estimate are
global autocorrelations on I. The triangular multiplicity is bounded by B. -/
theorem chen_all_sliding_fourier_middle_lags (N B D : ℕ) (I : Finset ℕ) (hI : I⊆Icc 0 N) (f : ℕ→ℂ) (θ : ℝ) :
    (∑j∈range (N+B),‖blockFourier (I.filter (fun n=>n≤j ∧ j<n+B)) f θ‖^2)≤
      (B:ℝ)*((2*(D:ℝ)+1)*(∑n∈I,‖f n‖^2)+
        ∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ) < |d|),
          ‖chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d‖) := by
  classical
  let V := Ioo (-(B:ℤ)) (B:ℤ)
  let K := range (N+B)
  let A (j : ℕ) := I.filter (fun n=>n≤j ∧ j<n+B)
  let C (d : ℤ) := chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d
  let M := ∑n∈I,‖f n‖^2
  have hM : 0≤M := sum_nonneg fun _ _=>sq_nonneg _
  have hV (j : ℕ) (_ : j∈K) (n : ℕ) (hn : n∈A j) (m : ℕ) (hm : m∈A j) : (n:ℤ)-m∈V := by
    obtain ⟨_,hna,hnb⟩ := mem_filter.mp hn
    obtain ⟨_,hma,hmb⟩ := mem_filter.mp hm
    exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have he := chen_block_fourier_lag_bound K A V hV f θ
  have hlag (d : ℤ) (_ : d∈V) : ‖chenBlockLag K A f d‖≤(B:ℝ)*‖C d‖ := by
    change ‖chenBlockLag (range (N+B)) (fun j=>I.filter (fun n=>n≤j ∧ j<n+B)) f d‖≤_
    rw [chen_all_sliding_block_lag N B I hI f d,Complex.norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B d.natAbs) (norm_nonneg _)
  have hu := he.trans (sum_le_sum hlag)
  rw [←mul_sum] at hu
  have hsmall (d : ℤ) (_ : d∈V.filter (fun d=>|d|≤(D:ℤ))) : ‖C d‖≤M := by
    simpa only [C,M,sum_singleton] using (chen_block_lag_le_input_energy ({0}:Finset ℕ) (fun _=>I) f d)
  have hsub : V.filter (fun d=>|d|≤(D:ℤ))⊆Icc (-(D:ℤ)) (D:ℤ) := fun _ h=>mem_Icc.mpr (abs_le.mp (mem_filter.mp h).2)
  have hcard : ((V.filter (fun d=>|d|≤(D:ℤ))).card:ℝ)≤2*(D:ℝ)+1 := by
    have hc : (Icc (-(D:ℤ)) (D:ℤ)).card=2*D+1 := by rw [Int.card_Icc];omega
    exact_mod_cast ((card_le_card hsub).trans_eq hc)
  have hl := sum_le_sum hsmall
  rw [sum_const,nsmul_eq_mul] at hl
  have ht := sum_filter_add_sum_filter_not V (fun d=>|d|≤(D:ℤ)) (fun d=>‖C d‖)
  simp only [not_le] at ht
  rw [←ht] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add (hl.trans (mul_le_mul_of_nonneg_right hcard hM)) le_rfl) (Nat.cast_nonneg _))

/-- The oscillation in the middle displacements can be retained at the common
frequency. Only the small displacements are estimated term by term. -/
theorem chen_sliding_fourier_signed_lags (N B D : ℕ) (I : Finset ℕ) (hI : I⊆Icc 0 N)
    (f : ℕ→ℂ) (θ : ℝ) :
    (∑j∈range (N+B),‖blockFourier (I.filter (fun n=>n≤j ∧ j<n+B)) f θ‖^2)≤
    (B:ℝ)*(2*(D:ℝ)+1)*(∑n∈I,‖f n‖^2)+
      (∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ) < |d|),
        Ex (θ*d)*(((B-d.natAbs:ℕ):ℂ)*chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d)).re := by
  classical
  let V := Ioo (-(B:ℤ)) (B:ℤ)
  let K := range (N+B)
  let A (j : ℕ) := I.filter (fun n=>n≤j ∧ j<n+B)
  let M := ∑n∈I,‖f n‖^2
  let C (d : ℤ) := chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d
  let w (d : ℤ) := Ex (θ*d)*(((B-d.natAbs:ℕ):ℂ)*C d)
  have hM : 0≤M := sum_nonneg (fun _ _=>sq_nonneg _)
  have hV (j : ℕ) (_ : j∈K) (n : ℕ) (hn : n∈A j) (m : ℕ) (hm : m∈A j) : (n:ℤ)-m∈V := by
    obtain ⟨_,hna,hnb⟩ := mem_filter.mp hn
    obtain ⟨_,hma,hmb⟩ := mem_filter.mp hm
    exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have hrow (d : ℤ) (_ : d∈V) : Ex (θ*d)*chenBlockLag K A f d=w d := by
    dsimp only [K,A,w,C]
    rw [chen_all_sliding_block_lag N B I hI f d]
  have he := chen_block_fourier_lag_identity K A V hV f θ
  rw [sum_congr rfl hrow] at he
  let S := V.filter (fun d=>|d|≤(D:ℤ))
  have hterm (d : ℤ) (_ : d∈S) : ‖w d‖≤(B:ℝ)*M := by
    have h := chen_block_lag_le_input_energy ({0}:Finset ℕ) (fun _=>I) f d
    simp only [sum_singleton] at h
    dsimp only [w]
    rw [Complex.norm_mul,norm_Ex,one_mul,Complex.norm_mul,Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast Nat.sub_le B d.natAbs) h (norm_nonneg _) (Nat.cast_nonneg _)
  have hs : S⊆Icc (-(D:ℤ)) (D:ℤ) := fun _ hd=>mem_Icc.mpr (abs_le.mp (mem_filter.mp hd).2)
  have hcard : (S.card:ℝ)≤2*(D:ℝ)+1 := by
    have hc : (Icc (-(D:ℤ)) (D:ℤ)).card=2*D+1 := by rw [Int.card_Icc];omega
    exact_mod_cast ((card_le_card hs).trans_eq hc)
  have hsmall := (Complex.re_le_norm (∑d∈S,w d)).trans ((norm_sum_le ..).trans (sum_le_sum hterm))
  rw [sum_const,nsmul_eq_mul] at hsmall
  have hp := sum_filter_add_sum_filter_not V (fun d=>|d|≤(D:ℤ)) w
  simp only [not_le] at hp
  rw [←hp] at he
  have hreal := congrArg Complex.re he
  rw [Complex.ofReal_re,Complex.add_re] at hreal
  change _≤(B:ℝ)*(2*(D:ℝ)+1)*M+(∑d∈V.filter (fun d=>(D:ℤ) < |d|),w d).re
  rw [hreal]
  exact add_le_add (hsmall.trans ((mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) hM)).trans_eq (by ring))) le_rfl

end Conjectures.Goldbach.ChenShortLag
