// Integer verification of the 1/3-level centered halo bounds, 1 <= n <= 9.
// Compile: g++ -std=c++17 -O3 check_many_intervals.cpp -o check_many_intervals
// Run with no argument to check through n=8, or pass 9 for the longer test.
// The continuous reductions and interpretation are in More-intervals.pdf.
// Use GCC or Clang, C++17, with signed 128-bit integer support.
// A simplex tableau helps find certificates. Each upper-bound leaf also
// checks its own nonnegative linear combination in the original coordinates.
#include <array>
#include <algorithm>
#include <vector>
#include <utility>
#include <stdexcept>
#include <iostream>
#include <numeric>
#include <string>
#include <cstdint>
#include <cstdlib>

using namespace std;
using Int=int64_t;
using Big=__int128_t;
constexpr int MAXN=9, W=2*MAXN;
constexpr Int LIMIT=Int(1)<<49;
using Row=array<Int,W>;
void check(bool ok,const char *name){ if(!ok)throw runtime_error(name); }
Int small(Big v){ check(v>=-LIMIT && v<=LIMIT,"integer safety bound exceeded"); return Int(v); }
Int exact(Big x,Int d){
    check(d!=0,"zero pivot denominator");
    if(x>=-Big(1LL<<61) && x<=Big(1LL<<61)){
        Int a=Int(x),b=a/d;
        check(b*d==a,"bad division");
        return small(b);
    }
    Big z=x/d;
    check(z*d==x,"non-integral pivot");
    return small(z);
}

struct Table {
    Int den=4;
    array<int,W> freeId{};
    vector<int> basicId;
    vector<Row> a;  // row zero is the objective. Last column is the constant term.
};
struct Cell {int i,j; Row left{},right{};};
struct Cut {vector<int> ids; int cols=0;};
struct Prover {
    int n,m;
    Int num,den; // claimed upper bound on the sum of the n-1 gaps
    vector<Cell> cells;
    vector<Cut> cuts;
    vector<vector<int>> wins;

    vector<Row> forms; // a variable is the value of its affine form, always >= 0
    vector<int> sides;
    Int visited=0,leaves=0,pivots=0;
    int create(Row r) {forms.push_back(r);return int(forms.size())-1;}
    static bool below(const Cell& p,const Cell& q){return p.i<=q.i && p.j<=q.j;}
    Prover(int n_,Int u,Int v):n(n_),m(2*n_-1),num(u),den(v){
        check(2<=n && n<=MAXN && 0<=num && num<100000000 && den>0 && den<100000000,"invalid input");
        // Coefficients in order a_0,...,a_(n-1), u_0,...,u_(n-2), constant.
        for(int i=0;i<m;i++){ Row r{};r[i]=1;create(r); }
        Row mass{}; mass[m]=1;
        for(int i=0;i<n;i++)mass[i]=-1;
        create(mass);
        for(int i=0;i<n-1;i++){
            Row cap{};cap[m]=3;cap[n+i]=-4;create(cap);
        }
        for(int i=0;i<n-1;i++){
            Row l{},r{};l[n+i]=r[n+i]=-2;
            for(int j=0;j<n;j++)(j<=i?l:r)[j]=3;
            sides.push_back(create(l));sides.push_back(create(r));
        }
        // Reverse the line if necessary to put the smaller outer gap first.
        if(n>2){Row cmp{};cmp[m-1]=1;cmp[n]=-1;sides.push_back(create(cmp));}
        // Endpoints are doubled throughout.
        for(int i=0;i<n;i++) for(int j=i;j<n;j++){
            Cell p{i,j};
            for(int k=0;k<j;k++){p.left[k]+=4;p.left[n+k]+=2;}
            for(int k=i;k<j;k++)p.left[k]-=3;
            for(int k=0;k<=i;k++)p.right[k]+=4;
            for(int k=0;k<i;k++)p.right[n+k]+=2;
            for(int k=i+1;k<=j;k++)p.right[k]+=3;
            cells.push_back(p);
        }
        // Nonempty proper ideals. Positive row lengths form a strictly
        // decreasing sequence drawn from 1,...,n.
        for(int mask=1;mask<(1<<n)-1;mask++){
            int len[MAXN]={},z=0;
            for(int k=n;k>0;k--) if(mask&(1<<(k-1)))len[z++]=k;
            auto inside=[&](const Cell&p){return p.j-p.i<len[p.i];};
            vector<Cell> top,bot;
            for(auto &p:cells){
                bool front=true;
                for(auto &q:cells)if(&q!=&p && inside(p)==inside(q)){
                    if(inside(p)?below(p,q):below(q,p)){front=false;break;}
                }
                if(front)(inside(p)?top:bot).push_back(p);
            }
            Cut cl; cl.cols=int(bot.size());
            for(auto &p:top)for(auto &q:bot){
                Row r{};for(int i=0;i<=m;i++)r[i]=p.right[i]-q.left[i];
                cl.ids.push_back(create(r));
            }
            check(!cl.ids.empty(),"empty cut");
            cuts.push_back(move(cl));
        }
        wins.resize(forms.size());
        for(auto& cl:cuts)for(int id:cl.ids)for(int jd:cl.ids)if(jd!=id){
            Row cp{};
            for(int k=0;k<=m;k++)cp[k]=forms[id][k]-forms[jd][k];
            // The differences for a cut are a rectangular array R_i-L_j.
            // Keep only comparisons within the same row or column. They imply
            // all the others by addition. Each cut uses consecutive form IDs.
            int i=id-cl.ids.front(),j=jd-cl.ids.front();
            if(i/cl.cols==j/cl.cols || i%cl.cols==j%cl.cols)wins[id].push_back(create(cp));
        }
        check(int(cuts.size())==(1<<n)-2,"ideal count");
        stable_sort(cuts.begin(),cuts.end(),[](const Cut&a,const Cut&b){return a.ids.size()<b.ids.size();});
    }
    // x_basic = (a[][m] - sum_j a[][j]*x_free[j])/den.
    // Start with u_i=(3-slack_i)/4. The objective is sum_i u_i.
    Table root(){
        Table t;t.a.resize(n+1);t.basicId.resize(n+1,-1);
        t.basicId[1]=m; t.a[1][m]=4;
        for(int j=0;j<n;j++){ t.freeId[j]=j;t.a[1][j]=4; }
        for(int j=0;j<n-1;j++){
            t.freeId[n+j]=m+1+j;
            t.basicId[j+2]=n+j;
            t.a[j+2][m]=3;t.a[j+2][n+j]=1;
            t.a[0][n+j]=1;t.a[0][m]+=3;
        }
        Int factor=Int(1)<<(2*(n-2));
        t.den*=factor;for(Row& x:t.a)for(Int& v:x)v*=factor;
        return t;
    }
    // Search only. Exact dual simplex with a common denominator.
    void insert(Table& t,int id){
        const Row& e=forms[id];Row b{};
        b[m]=e[m]*t.den;
        for(int j=0;j<m;j++)if(t.freeId[j]<m)b[j]=-e[t.freeId[j]]*t.den;
        for(size_t i=1;i<t.a.size();i++)if(t.basicId[i]<m){
            Int coeff=e[t.basicId[i]];
            if(coeff)for(int j=0;j<=m;j++)b[j]+=coeff*t.a[i][j];
        }
        for(int j=0;j<=m;j++)small(b[j]);
        t.a.push_back(b);t.basicId.push_back(id);
        for(int it=0;;it++){
            check(it<3000,"simplex search limit");
            int r=0;
            for(int i=1;i<(int)t.a.size();i++)
                if(t.a[i][m]<0 && (!r || t.basicId[i]<t.basicId[r]))r=i;
            if(!r)return;
            int k=-1;
            for(int j=0;j<m;j++)if(t.a[r][j]<0){
                if(k<0){k=j;continue;}
                Big cmp=Big(t.a[0][j])*t.a[r][k]-Big(t.a[0][k])*t.a[r][j];
                if(cmp>0 || (!cmp && t.freeId[j]<t.freeId[k]))k=j;
            }
            check(k>=0,"no pivot");
            Int p=-t.a[r][k],d=t.den;
            for(int i=0;i<(int)t.a.size();i++)if(i!=r){
                Int z=t.a[i][k];
                if(!z && d==p)continue;
                for(int j=0;j<=m;j++)if(j!=k)
                    t.a[i][j]=exact(Big(p)*t.a[i][j]+Big(z)*t.a[r][j],d);
                t.a[i][k]=z;
            }
            for(int j=0;j<=m;j++)t.a[r][j]=-t.a[r][j];
            t.a[r][k]=-d;
            swap(t.freeId[k],t.basicId[r]);t.den=p;
            pivots++;
        }
    }
    // Each leaf is checked in the original coordinates. The allowed forms are
    // all nonnegative coordinates, the mass bound, the cap on each gap, and
    // only those branch inequalities that occur on this path (including the
    // initial side inequalities and the orientation). Their nonnegative
    // combination has to be precisely a constant minus den * sum(u).
    // All table entries are bounded by 2^49. Forms have coefficients at most
    // 8 in magnitude. A row has <= 18 entries. Pivots and certificates use
    // 128-bit products. All partial sums in small rows fit signed 64 bits.
    void certify(const Table& t,const vector<int>& path){
        array<Big,W> checkSum{};
        for(int j=0;j<m;j++){
            int id=t.freeId[j];Int w=t.a[0][j];
            check(w>=0,"negative dual weight");
            check(id>=0 && (id<3*n-1 || find(path.begin(),path.end(),id)!=path.end()),"unavailable assumption");
            for(int k=0;k<=m;k++)checkSum[k]+=Big(w)*forms.at(id)[k];
        }
        for(int k=0;k<m;k++)check(checkSum[k]==(k<n?0:-t.den),"wrong linear combination");
        check(t.den>0 && checkSum[m]*den<=Big(num)*t.den,"insufficient bound");
        ++leaves;
    }
    Int value(const Row& f,const Row& v){
        Int z=0;
        for(int i=0;i<=m;i++)z+=f[i]*v[i];
        return z;
    }
    bool visit(const Table& t,vector<int>& path){
        ++visited;
        if(Big(t.a[0][m])*den<=Big(num)*t.den){certify(t,path);return true;}
        Row v{}; v[m]=t.den;
        for(size_t i=1;i<t.a.size();i++)if(t.basicId[i]<m)v[t.basicId[i]]=t.a[i][m];
        int pick=-1;
        double score=0; // order of branch exploration only
        for(int i=0;i<(int)cuts.size();i++){
            Int best=-(Int(1)<<61);
            for(int id:cuts[i].ids){
                best=max(best,value(forms[id],v));
                if(best>=0)break;
            }
            if(best<0){
                double k=double(cuts[i].ids.size()),z=double(best)*double(best)/(k*k*k);
                if(z>score){pick=i;score=z;}
            }
        }
        if(pick<0){
            Int g=gcd(t.a[0][m],t.den);
            cout<<"Larger configuration: "<<(t.a[0][m]+2*t.den)/g<<"/"<<t.den/g<<" : ";
            for(int j=0;j<m;j++){Int b=gcd(v[j],t.den);cout<<v[j]/b<<"/"<<t.den/b<<' ';}cout<<endl;
            return false;
        }
        // Cover every possibility. Some R_i-L_j is nonnegative, so at
        // least one maximizing pair occurs among the following children.
        for(int id:cuts[pick].ids){
            check(find(path.begin(),path.end(),id)==path.end(),"repeated branch");
            Table s=t;insert(s,id);path.push_back(id);
            for(int h:wins[id]){insert(s,h);path.push_back(h);}
            if(!visit(s,path))return false;
            path.resize(path.size()-1-wins[id].size());
        }
        return true;
    }
    bool run(){
        Table r=root();vector<int> path;
        for(int id:sides){insert(r,id);path.push_back(id);}
        bool ok=visit(r,path);
        cout<<"n="<<n<<" cuts="<<cuts.size()<<" nodes="<<visited<<" verified_leaves="<<leaves<<" pivots="<<pivots<<" result="<<(ok?"PASS":"FAIL")<<endl;
        return ok;
    }
};
// Lower bounds: use original black intervals. All coordinates and lengths
// below are doubled so that half-integers become integers. Numbers u2 are
// twice the gaps between SINGLE halos, not the original unpainted gaps.
struct Example {
    vector<Int> a,u2;
    Int numerator,denominator; // full ratio
};
const vector<Example> examples={
    {{1},{},2,1},
    {{1,1},{3},11,4},
    {{4,6,10},{12,30},61,20},
    {{3,3,7,7},{9,18,21},16,5},
    {{3,3,7,3,3},{9,18,18,9},65,19},
    {{15,15,35,15,9,6},{45,90,90,45,18},334,95},
    {{6,9,15,35,15,9,6},{18,45,90,90,45,18},343,95},
    {{30,45,75,175,75,45,18,12},{90,225,450,450,225,90,36},1733,475},
    {{12,18,45,75,175,75,45,18,12},{36,90,225,450,450,225,90,36},1751,475}
};
void verify_example(int n,const Example& e){
    auto &a=e.a; auto &g=e.u2;
    check(int(a.size())==n && int(g.size())==n-1,"shape of example");
    vector<Int> l(n),r(n);
    for(int i=0;i<n;i++){
        check(a[i]>0,"nonpositive length");
        if(i)l[i]=r[i-1]+g[i-1]+a[i-1]+a[i];
        r[i]=l[i]+2*a[i];
        if(i)check(r[i-1]<l[i],"overlapping black intervals");
    }
    vector<pair<Int,Int>> blocks;
    for(int i=0;i<n;i++){
        Int mass=0;
        for(int j=i;j<n;j++){
            mass+=a[j];
            Int lo=r[j]-3*mass,hi=l[i]+3*mass;
            if(lo<=hi)blocks.emplace_back(lo,hi);
        }
    }
    sort(blocks.begin(),blocks.end());
    Int head=blocks.at(0).first,tail=head;
    for(auto p:blocks){
        check(p.first<=tail,"disconnected example");
        tail=max(tail,p.second);
    }
    Int total=accumulate(a.begin(),a.end(),Int(0));
    check((tail-head)*e.denominator==2*total*e.numerator,"wrong attained value");
}
int main(int argc,char **argv) try {
    check(argc<=2,"optional argument is the last n to verify");
    int last=argc==2?stoi(argv[1]):8;
    check(1<=last && last<=int(examples.size()),"last n out of range");
    for(int n=1;n<=int(examples.size());n++){
        const auto& e=examples[n-1];
        verify_example(n,e);
        if(n>1){
            const auto& p=examples[n-2];
            check(e.numerator*p.denominator>p.numerator*e.denominator,"ratios must increase");
        }
    }
    cout<<"All nine lower examples verified by direct interval union."<<endl;
    for(int n=2;n<=last;n++){
        const auto& e=examples[n-1];
        Prover solver(n,e.numerator-2*e.denominator,e.denominator);
        if(!solver.run())return 2;
    }
    cout<<"All upper bounds through n="<<last<<" verified."<<endl;
    return 0;
} catch (exception const& e){cerr<<e.what()<<endl;return 1;}
